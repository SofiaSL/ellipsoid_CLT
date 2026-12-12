"""Environment checks and honest end-to-end benchmarks for ellipsoid search.

All optional numerical packages are imported inside functions.  XPU tensors do
not guarantee that every operation executes on the GPU: PyTorch 2.15 pins
torch-xpu-ops commit 1dda266ddce157e43453a12432f3a35619981456, whose
``XPUFallback.cpp`` lists ``_linalg_eigh.eigenvalues`` as a CPU fallback.  This
module therefore uses an explicit CPU eigensolver and times its transfers.

Sources checked 2026-12-10:
https://docs.pytorch.org/docs/2.15/notes/get_start_xpu.html
https://docs.pytorch.org/docs/main/generated/torch.xpu.get_device_properties.html
https://docs.pytorch.org/docs/main/generated/torch.xpu.synchronize.html
https://github.com/intel/torch-xpu-ops/blob/1dda266ddce157e43453a12432f3a35619981456/src/ATen/native/xpu/XPUFallback.cpp

Benchmarks measure synthetic iterations, not convergence or samples per second.
No GPU model, memory size, native FP64 throughput, or speedup is assumed.
"""

from __future__ import annotations

import contextlib
import importlib
import math
import platform
import statistics
import time


def _error(exc):
    return {"type": type(exc).__name__, "message": str(exc)}


def _serializable(value):
    if value is None or isinstance(value, (str, bool, int)):
        return value
    if isinstance(value, float):
        return value if math.isfinite(value) else str(value)
    if isinstance(value, (list, tuple)):
        return [_serializable(v) for v in value]
    if isinstance(value, dict):
        return {str(k): _serializable(v) for k, v in value.items()}
    return str(value)


def _properties(torch, index):
    props = torch.xpu.get_device_properties(index)
    names = (
        "name", "platform_name", "vendor", "device_id", "driver_version",
        "version", "total_memory", "has_fp64", "has_fp16", "has_atomic64",
        "max_compute_units", "gpu_eu_count", "max_work_group_size",
        "sub_group_sizes", "is_integrated_gpu", "architecture",
    )
    return {name: _serializable(getattr(props, name)) for name in names
            if hasattr(props, name)}


def _synchronize(torch, device):
    if torch is not None and str(device).startswith("xpu"):
        torch.xpu.synchronize(device)


@contextlib.contextmanager
def _cpu_thread_limit(cpu_threads, torch=None):
    """Limit both BLAS and Torch CPU threads, then restore their prior state."""
    if cpu_threads is not None and int(cpu_threads) < 1:
        raise ValueError("cpu_threads must be a positive integer or None")
    previous = None
    with contextlib.ExitStack() as stack:
        if cpu_threads is not None:
            try:
                ctl = importlib.import_module("threadpoolctl")
            except ImportError:
                ctl = None
            if ctl is not None:
                stack.enter_context(ctl.threadpool_limits(limits=int(cpu_threads)))
            if torch is not None:
                previous = torch.get_num_threads()
                torch.set_num_threads(int(cpu_threads))
        try:
            yield
        finally:
            if previous is not None:
                torch.set_num_threads(previous)


def doctor(smoke_size=64):
    """Return JSON-safe versions, actual XPU capabilities, and GEMM smoke tests.

    Missing packages or unavailable devices are reported, not treated as
    successful checks.  FP64 is probed when a device exists and has not explicitly
    reported that it lacks FP64.  A probe failure is preserved in the result.
    The smoke timings are diagnostics and are not performance predictions.
    """
    if int(smoke_size) < 1:
        raise ValueError("smoke_size must be positive")
    result = {
        "python": platform.python_version(),
        "platform": platform.platform(),
        "packages": {},
        "xpu": {"available": False, "devices": []},
        "projection_backend": "explicit CPU scipy.linalg.eigh",
    }
    modules = {}
    for name in ("numpy", "scipy", "torch", "threadpoolctl", "cvxpy"):
        try:
            module = importlib.import_module(name)
        except Exception as exc:
            result["packages"][name] = {"available": False, "error": _error(exc)}
        else:
            modules[name] = module
            result["packages"][name] = {
                "available": True,
                "version": str(getattr(module, "__version__", "unknown")),
            }
    torch = modules.get("torch")
    np = modules.get("numpy")
    if torch is None:
        result["xpu"]["reason"] = "PyTorch is not importable"
        return result
    if not hasattr(torch, "xpu"):
        result["xpu"]["reason"] = "This PyTorch build has no torch.xpu API"
        return result
    try:
        available = bool(torch.xpu.is_available())
        result["xpu"]["available"] = available
        if not available:
            result["xpu"]["reason"] = "No XPU available to this PyTorch process"
            return result
        count = int(torch.xpu.device_count())
        result["xpu"]["device_count"] = count
    except Exception as exc:
        result["xpu"]["error"] = _error(exc)
        return result
    for index in range(count):
        device_record = {"index": index, "smoke_tests": {}}
        result["xpu"]["devices"].append(device_record)
        try:
            device_record["properties"] = _properties(torch, index)
        except Exception as exc:
            device_record["properties_error"] = _error(exc)
        properties = device_record.get("properties", {})
        if np is None:
            device_record["smoke_error"] = "NumPy is unavailable"
            continue
        for dtype_name in ("float32", "float64"):
            if dtype_name == "float64" and properties.get("has_fp64") is False:
                device_record["smoke_tests"][dtype_name] = {
                    "status": "skipped", "reason": "Device reports has_fp64=False"}
                continue
            try:
                rng = np.random.default_rng(1729)
                a_cpu = rng.standard_normal((int(smoke_size), int(smoke_size))).astype(dtype_name)
                b_cpu = rng.standard_normal((int(smoke_size), int(smoke_size))).astype(dtype_name)
                device = f"xpu:{index}"
                with torch.inference_mode():
                    a = torch.from_numpy(a_cpu).to(device)
                    b = torch.from_numpy(b_cpu).to(device)
                    warmup = a @ b
                    _synchronize(torch, device)
                    start = time.perf_counter()
                    c = a @ b
                    _synchronize(torch, device)
                    elapsed = time.perf_counter() - start
                    actual = c.cpu().numpy().astype("float64")
                    reference = a_cpu.astype("float64") @ b_cpu.astype("float64")
                relative_error = float(np.linalg.norm(actual - reference)
                                       / max(np.linalg.norm(reference), 1e-300))
                tolerance = 2e-5 if dtype_name == "float32" else 1e-11
                passed = bool(np.isfinite(actual).all() and relative_error <= tolerance)
                device_record["smoke_tests"][dtype_name] = {
                    "status": "passed" if passed else "failed",
                    "synchronized_seconds": float(elapsed),
                    "matrix_size": int(smoke_size),
                    "relative_frobenius_error_vs_cpu_fp64": relative_error if math.isfinite(relative_error) else None,
                    "comparison_tolerance": tolerance,
                    "output_device": str(c.device),
                }
                del a, b, c, warmup
            except Exception as exc:
                device_record["smoke_tests"][dtype_name] = {
                    "status": "failed", "error": _error(exc)}
    return result


def _simplex_weights(eigenvalues, np):
    """Euclidean projection of eigenvalues onto the unit simplex."""
    ordered = eigenvalues[::-1].astype("float64", copy=False)
    css = np.cumsum(ordered, dtype=np.float64) - 1.0
    indices = np.arange(1, len(ordered) + 1)
    positive = ordered - css / indices > 0.0
    rho = int(np.flatnonzero(positive)[-1])
    theta = css[rho] / (rho + 1)
    return np.maximum(eigenvalues - theta, 0.0).astype(eigenvalues.dtype, copy=False)


def benchmark(d, n=None, device="numpy", dtype="float32", steps=20,
              cpu_threads=1, warmup=3, seed=1729):
    """Benchmark a complete matrix-free iteration, including CPU projection.

    Devices: ``numpy`` (NumPy/SciPy), ``cpu`` (Torch CPU/SciPy), or ``xpu[:i]``
    (Torch Intel GPU/SciPy).  Each synthetic iteration evaluates
    ``r = diag(Q T Q.T) - 1/n``, ``G = Q.T diag(r) Q``, then projects
    ``T - G/2`` onto PSD matrices of trace one.  Q is a synthetic Gaussian
    timing input, not a whitened random instance used for statistical inference.

    End-to-end timing has only necessary transfers and one final synchronization.
    A separate profiling pass synchronizes each component; its component totals
    need not equal the end-to-end timing.  Data generation and initial device
    upload are excluded; every per-iteration host/device transfer is included.
    """
    d, steps, warmup = int(d), int(steps), int(warmup)
    n = max(1, d * d // 4) if n is None else int(n)
    if d < 1 or n < 1 or steps < 1 or warmup < 0:
        raise ValueError("d, n, steps must be positive and warmup nonnegative")
    if dtype not in ("float32", "float64"):
        raise ValueError("dtype must be float32 or float64")
    if device not in ("numpy", "cpu", "xpu") and not str(device).startswith("xpu:"):
        raise ValueError("device must be numpy, cpu, or xpu[:index]")
    np = importlib.import_module("numpy")
    la = importlib.import_module("scipy.linalg")
    torch = None if device == "numpy" else importlib.import_module("torch")
    if str(device).startswith("xpu"):
        if not hasattr(torch, "xpu") or not torch.xpu.is_available():
            raise RuntimeError("XPU requested, but no Intel GPU is available to PyTorch")
        props = torch.xpu.get_device_properties(device)
        if dtype == "float64" and getattr(props, "has_fp64", None) is False:
            raise RuntimeError("The selected XPU device reports has_fp64=False")
        device_name = str(props.name)
    else:
        device_name = platform.processor() or "CPU"
    rng = np.random.default_rng(int(seed))
    q_cpu = (rng.standard_normal((n, d)) / math.sqrt(n)).astype(dtype)
    initial_t = np.eye(d, dtype=dtype) / d
    components = (
        "forward_residual", "adjoint_and_step", "device_to_host",
        "cpu_eigh", "simplex", "cpu_reconstruction", "host_to_device",
    )
    samples = {name: [] for name in components}

    with _cpu_thread_limit(cpu_threads, torch), contextlib.ExitStack() as stack:
        if torch is not None:
            stack.enter_context(torch.inference_mode())
            q = torch.from_numpy(q_cpu).to(device)
            t = torch.from_numpy(initial_t).to(device)
        else:
            q, t = q_cpu, initial_t
        _synchronize(torch, device)

        def iteration(t, profile=False):
            last = time.perf_counter()

            def mark(name):
                nonlocal last
                if profile:
                    _synchronize(torch, device)
                    now = time.perf_counter()
                    samples[name].append(now - last)
                    last = now

            r = (q @ t * q).sum(axis=1) - 1.0 / n
            mark("forward_residual")
            g = q.T @ (r[:, None] * q)
            h = t - 0.25 * (g + g.T)
            mark("adjoint_and_step")
            h_cpu = h.detach().cpu().numpy() if torch is not None else h
            mark("device_to_host")
            # Match the production solver: project in CPU FP64 even when
            # matrix products on the selected device use FP32.
            h64 = np.asarray(h_cpu, dtype=np.float64)
            h_eig = np.array(0.5 * (h64 + h64.T), order="F", copy=True)
            w, v = la.eigh(h_eig, overwrite_a=True, check_finite=False, driver="evd")
            mark("cpu_eigh")
            projected = _simplex_weights(w, np)
            mark("simplex")
            next_cpu = np.ascontiguousarray((v * projected) @ v.T, dtype=dtype)
            mark("cpu_reconstruction")
            next_t = torch.from_numpy(next_cpu).to(device) if torch is not None else next_cpu
            mark("host_to_device")
            return next_t

        for _ in range(warmup):
            t = iteration(t)
        _synchronize(torch, device)
        start = time.perf_counter()
        for _ in range(steps):
            t = iteration(t)
        _synchronize(torch, device)
        full_elapsed = time.perf_counter() - start
        profile_steps = min(steps, 5)
        for _ in range(profile_steps):
            _synchronize(torch, device)
            t = iteration(t, profile=True)
        _synchronize(torch, device)
        last_cpu = t.detach().cpu().numpy() if torch is not None else t
        last_eigenvalues = la.eigvalsh(last_cpu, check_finite=False)
        try:
            ctl = importlib.import_module("threadpoolctl")
            threadpools = [{k: pool.get(k) for k in
                           ("user_api", "internal_api", "num_threads", "version")}
                          for pool in ctl.threadpool_info()]
        except ImportError:
            threadpools = None

    return {
        "d": d, "n": n, "device": str(device), "device_name": device_name,
        "dtype": dtype, "seed": int(seed), "steps": steps, "warmup": warmup,
        "cpu_threads_requested": cpu_threads, "observed_threadpools": threadpools,
        "point_matrix_bytes": int(q_cpu.nbytes),
        "projection_backend": "CPU scipy.linalg.eigh(driver='evd') plus simplex and reconstruction",
        "projection_dtype": "float64",
        "end_to_end_seconds": float(full_elapsed),
        "seconds_per_iteration": float(full_elapsed / steps),
        "complete_iterations_per_second": float(steps / full_elapsed),
        "component_profile_steps": profile_steps,
        "component_seconds_mean": {name: float(statistics.mean(values))
                                   for name, values in samples.items()},
        "component_seconds_median": {name: float(statistics.median(values))
                                     for name, values in samples.items()},
        "component_profile_note": "Separate profiling pass synchronizes each component; totals need not equal full-loop time.",
        "scope": "Single-instance residual, adjoint, step, CPU spectrahedron projection, and per-iteration transfers; not convergence or trial throughput.",
        "final_trace": float(np.trace(last_cpu)),
        "final_min_eigenvalue": float(last_eigenvalues[0]),
        "final_finite": bool(np.isfinite(last_cpu).all()),
        "versions": {"numpy": str(np.__version__),
                     "scipy": str(importlib.import_module("scipy").__version__),
                     "torch": str(torch.__version__) if torch is not None else None},
    }
