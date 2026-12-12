#!/usr/bin/env python3
"""Build the project and run the checks.

usage: python3 scripts/build.py [--threads N] [--skip-cache] [--no-prune] [--check-only]

Steps: fetch the Mathlib cache, `lake build` (with the setup-file pruner running alongside, see
docs/building.md), then the axiom audit and the main-statement pin. Exits non-zero on any failure.
"""
import argparse
import os
import subprocess
import sys

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))


def run(cmd, env=None):
    print('\n$ ' + ' '.join(cmd), flush=True)
    r = subprocess.run(cmd, cwd=REPO, env=env)
    if r.returncode != 0:
        sys.exit(f'FAILED (exit {r.returncode}): {" ".join(cmd)}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--threads', type=int, default=os.cpu_count() or 1,
                    help='LEAN_NUM_THREADS (default: all cores; about 3 GB RAM per thread)')
    ap.add_argument('--skip-cache', action='store_true', help='skip `lake exe cache get`')
    ap.add_argument('--no-prune', action='store_true',
                    help='do not run the setup-file pruner (needs about 28 GB extra disk)')
    ap.add_argument('--check-only', action='store_true',
                    help='skip the build and only run the audit and the statement pin')
    args = ap.parse_args()

    env = dict(os.environ, LEAN_NUM_THREADS=str(args.threads))

    if not args.check_only:
        if not args.skip_cache:
            run(['lake', 'exe', 'cache', 'get'], env)
        pruner = None
        if not args.no_prune:
            pruner = subprocess.Popen(
                [sys.executable, os.path.join(REPO, 'scripts', 'prune_lake_setup_json.py'),
                 '--watch', '60'], cwd=REPO)
        try:
            run(['lake', 'build'], env)
        finally:
            if pruner:
                pruner.terminate()
                pruner.wait()

    run(['lake', 'env', 'lean', 'scripts/check_axioms.lean'], env)
    run(['lake', 'env', 'lean', 'scripts/check_main_statements.lean'], env)
    print('\nOK: build, axiom audit and statement pin all passed.')


if __name__ == '__main__':
    main()
