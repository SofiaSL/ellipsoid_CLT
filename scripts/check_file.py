#!/usr/bin/env python3
"""Compile single files against the already built libraries, with the lakefile's options.

usage: python3 scripts/check_file.py [-j N] [--warnings] FILE_OR_MODULE...

Prints only the errors (with their messages) and a one-line summary per file; `--warnings` also
prints warnings and infos. The repository still has a few hundred linter warnings that would
otherwise bury the one error that matters.

Takes `Ellipsoid/CLT/threshold.lean` or `Ellipsoid.CLT.threshold`. Use it for a fast edit-check loop on a file whose
imports are built (`python3 scripts/build.py` first). It does not rebuild dependents, so a change
to a statement must still be checked with a full build. Exits non-zero if any file has an error.
"""
import argparse
import os
import re
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))


def options():
    with open(os.path.join(REPO, 'lakefile.toml'), 'rb') as f:
        opts = tomllib.load(f).get('leanOptions', {})
    def flat(d, prefix=''):
        for k, v in d.items():
            if isinstance(v, dict):
                yield from flat(v, prefix + k + '.')
            else:
                yield prefix + k, v
    return [f'-D{k}={str(v).lower() if isinstance(v, bool) else v}' for k, v in flat(opts)]


def check(path):
    cmd = ['lake', 'env', 'lean', *options(), path]
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    r = subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True)
    out = (r.stdout + r.stderr).strip()
    return path, r.returncode, out


HEADER = re.compile(r'^\S+\.lean:\d+:\d+: (error|warning|info):')


def errors_only(out):
    """Keep only the message blocks whose header says `error`."""
    keep, on = [], False
    for line in out.split('\n'):
        m = HEADER.match(line)
        if m:
            on = m.group(1) == 'error'
        if on:
            keep.append(line)
    return '\n'.join(keep)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('files', nargs='+')
    ap.add_argument('-j', type=int, default=os.cpu_count() or 1)
    ap.add_argument('--warnings', action='store_true', help='also print warnings and infos')
    args = ap.parse_args()
    paths = [f if f.endswith('.lean') else f.replace('.', '/') + '.lean' for f in args.files]
    bad = 0
    with ThreadPoolExecutor(args.j) as ex:
        for path, code, out in ex.map(check, paths):
            nerr = out.count(': error:')
            print(f'{path}: {"FAILED" if code else "ok"} ({nerr} errors, {out.count(": warning:")} warnings)')
            shown = out if args.warnings else errors_only(out)
            if shown and (code or len(paths) == 1):
                print(shown)
            bad += code != 0
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
