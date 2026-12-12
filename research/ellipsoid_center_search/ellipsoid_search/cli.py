"""Command-line entry point. Run `python -m ellipsoid_search --help`."""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import os
from pathlib import Path
import sys

from .experiment import (Checkpoint, grid_jobs, json_safe, metadata, read_records,
                         run_grid_job, run_threshold, trial_id)


def dump(value, path=None):
    text = json.dumps(json_safe(value), indent=2, sort_keys=True, allow_nan=False) + "\n"
    if path:
        Path(path).parent.mkdir(parents=True, exist_ok=True)
        Path(path).write_text(text)
    else:
        print(text, end="")


def solver_config(args):
    return {
        "threads": args.threads,
        "retry_factor": args.retry_factor,
        "witness_directory": getattr(args, "witnesses", None),
        "solver": {"device": args.device, "dtype": args.dtype,
                   "max_iter": args.max_iter, "check_every": args.check_every,
                   "eig_device": args.eig_device, "verification_mode": args.verification_mode,
                   "certificate_tol": args.certificate_tol, "equality_tol": args.equality_tol,
                   "floor_fraction": args.floor_fraction, "cg_maxiter": args.cg_maxiter},
    }


def preflight(args):
    args.dims = list(dict.fromkeys(args.dims))
    if any(d < 4 for d in args.dims):
        raise ValueError("Experiment dimensions must be >=4")
    if args.seed < 0 or args.reps < 1 or args.threads < 1:
        raise ValueError("Require nonnegative seed, positive reps and threads")
    if getattr(args, "workers", 1) < 1:
        raise ValueError("workers must be positive")
    if args.max_iter < 1 or args.check_every < 1 or args.retry_factor < 1:
        raise ValueError("Iteration budgets and retry-factor must be positive")
    if args.device == "xpu":
        try:
            import torch
        except ImportError as exc:
            raise RuntimeError("Install the official PyTorch XPU wheel first; see README.md") from exc
        if not hasattr(torch, "xpu") or not torch.xpu.is_available():
            raise RuntimeError("XPU is unavailable. Run the doctor command and check the Intel driver/XPU wheel.")
        if getattr(args, "workers", 1) != 1:
            raise ValueError("Use one GPU worker; independent GPU processes compete for the same device")
    elif args.device == "cpu":
        try:
            import torch
        except ImportError as exc:
            raise RuntimeError("--device cpu uses Torch CPU; --device numpy requires no Torch") from exc


def cmd_grid(args):
    preflight(args)
    offsets = [float(v) for v in args.offsets.split(",")]
    if not offsets or not all(__import__("math").isfinite(v) for v in offsets):
        raise ValueError("Offsets must be a comma-separated list of finite numbers")
    with Checkpoint(args.output) as checkpoint:
        existing = read_records([args.output])
        jobs = list(grid_jobs(args.dims, offsets, args.reps, args.seed, existing,
                              retry_unknown=args.retry_unknown,
                              shard_index=args.shard_index, shards=args.shards))
        checkpoint.append(metadata(args))
        print(f"{len(jobs)} pending trials; each (d,n,rep) uses an independent Gaussian cloud.", flush=True)
        config = solver_config(args)
        if args.workers == 1:
            results = (run_grid_job((job, config)) for job in jobs)
            pool = None
        else:
            import multiprocessing
            pool = ProcessPoolExecutor(max_workers=args.workers,
                                       mp_context=multiprocessing.get_context("spawn"))
            futures = [pool.submit(run_grid_job, (job, config)) for job in jobs]
            results = (future.result() for future in as_completed(futures))
        counts = {"feasible": 0, "infeasible": 0, "unknown": 0}
        try:
            for done, row in enumerate(results, 1):
                checkpoint.append(row)
                counts[row["status"]] += 1
                print(f"[{done}/{len(jobs)}] d={row['d']} n={row['n']} rep={row['rep']} "
                      f"{row['status']} iterations={row.get('iterations')} "
                      f"seconds={row['wall_seconds']:.3f} counts={counts}", flush=True)
        finally:
            if pool:
                pool.shutdown(wait=True, cancel_futures=True)
    if args.report:
        from .analysis import summarize
        dump(summarize(read_records([args.output])), args.report)


def cmd_threshold(args):
    preflight(args)
    if args.bracket_width < 0 or args.max_calls < 1:
        raise ValueError("Require nonnegative bracket-width and positive max-calls")
    config = solver_config(args)
    with Checkpoint(args.output) as checkpoint:
        existing = {row["trial_id"]: row for row in read_records([args.output])}
        checkpoint.append(metadata(args))
        for rep in range(args.reps):
            for d in args.dims:
                key = trial_id(args.seed, d, 0, rep, threshold=True)
                if key in existing and (existing[key]["hi"]-existing[key]["lo"] <= args.bracket_width
                                        or not args.retry_unknown):
                    continue
                row = run_threshold(d, rep, args.seed, config,
                                    bracket_width=args.bracket_width, max_calls=args.max_calls)
                checkpoint.append(row)
                print(f"d={d} rep={rep}: N in [{row['lo']},{row['hi']}] "
                      f"calls={len(row['queries'])} seconds={row['wall_seconds']:.3f}", flush=True)
    if args.report:
        from .analysis import summarize
        dump(summarize(read_records([args.output])), args.report)


def cmd_analyze(args):
    from .analysis import summarize
    report = summarize(read_records(args.inputs), bootstrap=args.bootstrap, seed=args.seed,
                       continuity_correction=args.continuity_correction)
    dump(report, args.output)


def cmd_doctor(args):
    from .diagnostics import doctor
    dump(doctor(), args.output)


def cmd_benchmark(args):
    from .diagnostics import benchmark
    results = []
    for d in args.dims:
        for device in args.devices:
            try:
                result = benchmark(d=d, device=device, dtype=args.dtype,
                                   steps=args.steps, cpu_threads=args.threads)
            except (ImportError, RuntimeError) as exc:
                result = {"d": d, "device": device, "error": str(exc)}
            results.append(result)
            print(json.dumps(json_safe(result), sort_keys=True), flush=True)
    if args.output:
        dump(results, args.output)


def cmd_compare(args):
    from .reference import reference_solve
    from .solver import solve
    from .experiment import trial_rng
    from threadpoolctl import threadpool_limits
    import math
    results = []
    with threadpool_limits(limits=args.threads):
        for d in args.dims:
            for offset in [float(t) for t in args.offsets.split(",")]:
                n = max(d, math.floor(d*d/4 + offset*d + 0.5))
                for rep in range(args.reps):
                    X = trial_rng(args.seed, d, n, rep).standard_normal((n, d))
                    fast = solve(X, device=args.device, dtype=args.dtype,
                                 max_iter=args.max_iter, check_every=args.check_every,
                                 eig_device=args.eig_device, verification_mode=args.verification_mode,
                                 certificate_tol=args.certificate_tol, equality_tol=args.equality_tol,
                                 floor_fraction=args.floor_fraction, cg_maxiter=args.cg_maxiter)
                    ref = reference_solve(X)
                    row = {"d": d, "n": n, "rep": rep,
                           "matrix_free": json_safe(fast), "reference": json_safe(ref)}
                    a, b = fast["status"], ref["status"]
                    row["contradiction"] = a != b and "unknown" not in (a, b)
                    results.append(row)
                    print(f"d={d} n={n} rep={rep}: matrix-free={a}, reference={b}", flush=True)
    report = {"checks": results, "contradictions": sum(r["contradiction"] for r in results)}
    if args.output:
        dump(report, args.output)
    else:
        dump(report)
    if report["contradictions"]:
        raise RuntimeError("Independent solvers disagree; inspect samples before running inference")


def main(argv=None):
    parser = argparse.ArgumentParser(description="Search the Gaussian ellipsoid-fitting CLT center")
    commands = parser.add_subparsers(dest="command", required=True)
    default_threads = min(8, max(1, (os.cpu_count() or 2)-1))

    def common_solver(p):
        p.add_argument("--device", choices=["numpy", "cpu", "xpu"], default="numpy")
        p.add_argument("--dtype", choices=["float32", "float64"], default="float32")
        p.add_argument("--max-iter", type=int, default=20000)
        p.add_argument("--check-every", type=int, default=100)
        p.add_argument("--eig-device", choices=["cpu", "device", "auto"], default="cpu",
                       help="Explicit CPU projection is recommended for current PyTorch XPU")
        p.add_argument("--verification-mode", choices=["auto", "cg", "dense"], default="auto")
        p.add_argument("--certificate-tol", type=float, default=1e-8)
        p.add_argument("--equality-tol", type=float, default=1e-10)
        p.add_argument("--floor-fraction", type=float, default=1e-5,
                       help="Search T >= floor-fraction/d I; unresolved trials may need a smaller floor")
        p.add_argument("--cg-maxiter", type=int, default=1000)
        p.add_argument("--threads", type=int, default=default_threads,
                       help="CPU BLAS threads per worker")

    def experiment_options(p):
        common_solver(p)
        p.add_argument("--dims", nargs="+", type=int, default=[32, 48, 64])
        p.add_argument("--reps", type=int, default=20)
        p.add_argument("--seed", type=int, default=20261210)
        p.add_argument("--retry-factor", type=int, default=1,
                       help="Optional same-sample warm retry with this times max-iter")
        p.add_argument("--retry-unknown", action="store_true")
        p.add_argument("--output", required=True, help="Resumable append-only JSONL checkpoint")
        p.add_argument("--report", help="Optional analysis JSON written at completion")

    p = commands.add_parser("grid", help="Independent fixed-n feasibility trials (recommended first)")
    experiment_options(p)
    p.add_argument("--offsets", default="-0.5,0,0.25,0.5,1",
                   help="Comma-separated t for n=round(d²/4+t*d); use --offsets=-0.5,0,...")
    p.add_argument("--workers", type=int, default=1, help="CPU workers; use exactly one for XPU")
    p.add_argument("--shards", type=int, default=1)
    p.add_argument("--shard-index", type=int, default=0)
    p.add_argument("--witnesses", help="Optional directory for compressed accepted witnesses")
    p.set_defaults(func=cmd_grid)

    p = commands.add_parser("threshold", help="Bracket N_d with coupled Gaussian prefixes")
    experiment_options(p)
    p.add_argument("--bracket-width", type=int, default=1,
                   help="Target hi-lo for the inclusive integer interval [lo,hi]; 0 means exact")
    p.add_argument("--max-calls", type=int, default=32)
    p.set_defaults(func=cmd_threshold)

    p = commands.add_parser("analyze", help="Fit centers and widths; retain unresolved outcomes")
    p.add_argument("inputs", nargs="+")
    p.add_argument("--output")
    p.add_argument("--bootstrap", type=int, default=0)
    p.add_argument("--seed", type=int, default=123)
    p.add_argument("--continuity-correction", type=float, default=0.5)
    p.set_defaults(func=cmd_analyze)

    p = commands.add_parser("doctor", help="Report actual XPU availability and FP64 capability")
    p.add_argument("--output")
    p.set_defaults(func=cmd_doctor)

    p = commands.add_parser("benchmark", help="Time matmuls, CPU eigensolves, and transfers")
    p.add_argument("--dims", nargs="+", type=int, default=[64, 128, 256])
    p.add_argument("--devices", nargs="+", choices=["numpy", "cpu", "xpu"], default=["numpy", "xpu"])
    p.add_argument("--dtype", choices=["float32", "float64"], default="float32")
    p.add_argument("--steps", type=int, default=20)
    p.add_argument("--threads", type=int, default=default_threads)
    p.add_argument("--output")
    p.set_defaults(func=cmd_benchmark)

    p = commands.add_parser("compare", help="Independent small-d CVXPY/Clarabel comparison")
    common_solver(p)
    p.add_argument("--dims", nargs="+", type=int, default=[8, 12, 16])
    p.add_argument("--offsets", default="-0.5,0.25,1")
    p.add_argument("--reps", type=int, default=5)
    p.add_argument("--seed", type=int, default=1234)
    p.add_argument("--output")
    p.set_defaults(func=cmd_compare)

    args = parser.parse_args(argv)
    try:
        args.func(args)
    except KeyboardInterrupt:
        print("Interrupted. Completed samples are checkpointed; rerun the same command to resume.", file=sys.stderr)
        raise SystemExit(130)
    except (ValueError, RuntimeError, ImportError) as exc:
        parser.exit(2, f"error: {exc}\n")


if __name__ == "__main__":
    main()
