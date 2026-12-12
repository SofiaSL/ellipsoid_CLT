"""Reproducible experiments and append-only checkpoints.

The Gaussian draws stay in FP64 on the CPU.  Changing the optimization
precision or device therefore does not change the mathematical sample.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import platform
import time
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

from . import __version__


def json_safe(value):
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return json_safe(value.item())
    if isinstance(value, dict):
        return {str(k): json_safe(v) for k, v in value.items() if not str(k).startswith("_")}
    if isinstance(value, (list, tuple)):
        return [json_safe(v) for v in value]
    if isinstance(value, float) and not math.isfinite(value):
        return None
    if isinstance(value, Path):
        return str(value)
    return value


def trial_rng(seed, d, n, rep, *, threshold=False):
    # PCG64DXSM and explicit integer components give order-independent samples.
    entropy = [int(seed), int(d), 0 if threshold else int(n), int(rep), 2 if threshold else 1]
    return np.random.Generator(np.random.PCG64DXSM(np.random.SeedSequence(entropy)))


def trial_id(seed, d, n, rep, *, threshold=False):
    mode = "threshold" if threshold else "grid"
    return f"{mode}:{seed}:{d}:{0 if threshold else n}:{rep}"


def source_hash():
    digest = hashlib.sha256()
    for path in sorted(Path(__file__).parent.glob("*.py")):
        digest.update(path.name.encode())
        digest.update(path.read_bytes())
    return digest.hexdigest()


def metadata(args):
    import scipy
    return {
        "type": "metadata", "schema_version": 1, "package_version": __version__,
        "source_sha256": source_hash(), "unix_time": time.time(),
        "python": platform.python_version(), "platform": platform.platform(),
        "numpy": np.__version__, "scipy": scipy.__version__,
        "rng": "PCG64DXSM/SeedSequence", "sampling_dtype": "float64",
        "model": "iid N(0,I_d); exists S positive semidefinite with x_i^T S x_i = 1",
        "arguments": {k: v for k, v in vars(args).items() if k != "func"},
    }


def read_records(paths, *, strict=True):
    """Return the last record for each sample; retries are not new observations."""
    latest = {}
    for name in paths:
        path = Path(name)
        raw_lines = path.read_text().splitlines()
        for index, line in enumerate(raw_lines):
            if not line.strip():
                continue
            try:
                row = json.loads(line)
            except json.JSONDecodeError as exc:
                if not strict and index == len(raw_lines) - 1:
                    import warnings
                    warnings.warn(f"Ignoring incomplete final JSONL record in {path}")
                    break
                raise ValueError(f"Invalid JSON in {path}:{index + 1}") from exc
            if row.get("type") not in ("trial", "threshold"):
                continue
            key = row.get("trial_id")
            if key is None:
                raise ValueError(f"Missing trial_id in {path}:{index + 1}")
            prior = latest.get(key)
            if prior is not None:
                stable_fields = ["type", "d", "n", "seed", "rep"]
                if any(prior.get(k) != row.get(k) for k in stable_fields):
                    raise ValueError(f"Conflicting sample identities for {key}")
                # A less accurate rerun must not silently erase a resolved label.
                if (prior.get("type") == "trial"
                        and prior.get("status") in ("feasible", "infeasible")):
                    if row.get("status") == "unknown":
                        continue
                    if row.get("status") != prior.get("status"):
                        raise ValueError(f"Classification disagreement for {key}; audit this sample")
                if prior.get("type") == "threshold":
                    row = dict(row)
                    row["lo"] = max(int(prior["lo"]), int(row["lo"]))
                    row["hi"] = min(int(prior["hi"]), int(row["hi"]))
                    if row["lo"] > row["hi"]:
                        raise ValueError(f"Contradictory threshold brackets for {key}; audit this sample")
                    row["width"] = row["hi"]-row["lo"]
                    if "target_width" in row:
                        row["status"] = "bracketed" if row["width"] <= row["target_width"] else "unresolved"
            latest[key] = row
    return list(latest.values())


class Checkpoint:
    """Exclusive local writer. A complete line is fsynced after every sample."""

    def __init__(self, path):
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.file = None

    def __enter__(self):
        self.file = self.path.open("a+", buffering=1)
        try:
            import fcntl
            fcntl.flock(self.file.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            self.file.close()
            raise RuntimeError(f"Another process is writing {self.path}; use separate shard files") from exc
        except ImportError:
            pass
        # Repair only an interrupted final record, preserving all complete lines.
        self.file.seek(0)
        text = self.file.read()
        if text and not text.endswith("\n"):
            last_newline = text.rfind("\n")
            tail = text[last_newline + 1:]
            try:
                json.loads(tail)
            except json.JSONDecodeError:
                self.file.seek(0)
                self.file.truncate(0)
                self.file.write(text[:last_newline + 1])
            else:
                self.file.seek(0, os.SEEK_END)
                self.file.write("\n")
        self.file.seek(0, os.SEEK_END)
        return self

    def append(self, record):
        self.file.write(json.dumps(json_safe(record), sort_keys=True, allow_nan=False) + "\n")
        self.file.flush()
        os.fsync(self.file.fileno())

    def __exit__(self, *exc):
        self.file.close()


def grid_jobs(dims, offsets, reps, seed, existing=(), *, retry_unknown=False,
              shard_index=0, shards=1):
    completed = {r["trial_id"]: r for r in existing}
    if shards < 1 or not 0 <= shard_index < shards:
        raise ValueError("Require 0 <= shard-index < shards")
    sequence = 0
    # Interleave n values across replicates, preserving a useful partial run.
    for rep in range(reps):
        for d in dims:
            ns = sorted({max(1, int(math.floor(d*d/4 + float(t)*d + 0.5))) for t in offsets})
            for n in ns:
                ident = trial_id(seed, d, n, rep)
                selected = sequence % shards == shard_index
                sequence += 1
                if not selected:
                    continue
                old = completed.get(ident)
                if old and not (retry_unknown and old.get("status") == "unknown"):
                    continue
                yield {"type": "trial", "trial_id": ident, "seed": seed,
                       "d": d, "n": n, "rep": rep,
                       "offset": (n-d*d/4)/d}


def _save_witness(row, result, directory):
    witness = result.get("_witness")
    if witness is None or directory is None:
        return
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    name = row["trial_id"].replace(":", "_") + ".npz"
    path = directory / name
    data = witness if isinstance(witness, dict) else {"witness": witness}
    arrays = {k: v for k, v in data.items() if isinstance(v, (np.ndarray, int, float, str))}
    arrays["sample_metadata"] = json.dumps(json_safe(row), sort_keys=True)
    np.savez_compressed(path, **arrays)
    row["witness_path"] = str(path.resolve())


def run_grid_job(payload):
    row, config = payload
    from .solver import solve
    X = trial_rng(row["seed"], row["d"], row["n"], row["rep"]).standard_normal((row["n"], row["d"]))
    started = time.perf_counter()
    with threadpool_limits(limits=config["threads"]):
        result = solve(X, **config["solver"])
        attempts = [json_safe(result)]
        if result["status"] == "unknown" and config.get("retry_factor", 1) > 1:
            options = dict(config["solver"])
            options["max_iter"] *= config["retry_factor"]
            # A rerun uses identical FP64 Gaussian inputs and the original-coordinate warm state.
            result = solve(X, warm=result.get("_warm"), **options)
            attempts.append(json_safe(result))
    row = dict(row)
    row.update(json_safe(result))
    row["wall_seconds"] = time.perf_counter() - started
    row["attempts"] = attempts
    row["solver_config"] = config["solver"]
    _save_witness(row, result, config.get("witness_directory"))
    return row


def run_threshold(d, rep, seed, config, *, bracket_width=1, max_calls=32):
    """Coupled-prefix search retaining an honest integer interval for N_d.

    The a.s. endpoints d <= N_d <= d(d+1)/2 are for Gaussian data only.
    Unknown solves never move either endpoint. The largest still-unqueried
    subinterval is searched next, so one difficult prefix need not block all work.
    """
    from .solver import solve
    rng = trial_rng(seed, d, 0, rep, threshold=True)
    X = np.empty((0, d), dtype=np.float64)
    lower, upper_failure = d, d*(d+1)//2 + 1
    queries, warm = [], None
    initial = int(math.floor(d*d/4 + d/4 + 0.5))
    started = time.perf_counter()
    with threadpool_limits(limits=config["threads"]):
        for call in range(max_calls):
            if upper_failure - lower - 1 <= bracket_width:
                break
            tried = {q["n"] for q in queries}
            if call == 0 and lower < initial < upper_failure:
                n = initial
            else:
                cuts = sorted({lower, upper_failure} | {n for n in tried if lower < n < upper_failure})
                gap_left, gap_right = max(zip(cuts[:-1], cuts[1:]), key=lambda ab: ab[1]-ab[0])
                if gap_right-gap_left <= 1:
                    break
                n = (gap_left+gap_right)//2
            if n > len(X):
                X = np.concatenate((X, rng.standard_normal((n-len(X), d))), axis=0)
            result = solve(X[:n], warm=warm, **config["solver"])
            attempts = [json_safe(result)]
            if result["status"] == "unknown" and config.get("retry_factor", 1) > 1:
                options = dict(config["solver"])
                options["max_iter"] *= config["retry_factor"]
                result = solve(X[:n], warm=result.get("_warm"), **options)
                attempts.append(json_safe(result))
            warm = result.get("_warm")
            record = {"n": n, **json_safe(result), "attempts": attempts}
            queries.append(record)
            if result["status"] == "feasible":
                lower = max(lower, n)
            elif result["status"] == "infeasible":
                upper_failure = min(upper_failure, n)
    return {
        "type": "threshold", "trial_id": trial_id(seed, d, 0, rep, threshold=True),
        "seed": seed, "d": d, "rep": rep, "lo": lower, "hi": upper_failure-1,
        "width": upper_failure-lower-1, "target_width": bracket_width,
        "status": "bracketed" if upper_failure-lower-1 <= bracket_width else "unresolved",
        "queries": queries, "solver_config": config["solver"],
        "wall_seconds": time.perf_counter()-started,
    }
