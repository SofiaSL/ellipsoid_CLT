#!/usr/bin/env python3
"""Delete the `.setup.json` files that Lake no longer needs.

Before it compiles a module, Lake 5.0 writes `.lake/build/ir/<module>.setup.json`, 5-7 MB because
it lists the artifacts of every transitive import, and it never deletes the file. A full build of
this project (about 4,100 modules) leaves about 27 GB of them; on 2026-11-22 they filled the disk
and stopped a clean rebuild. Lake writes the module's `.trace` only after the compile has finished
and does not read the setup file again, so a setup file whose `.trace` is at least as new is safe
to delete. Files of modules still compiling, or never compiled, are kept.

usage: python3 scripts/prune_lake_setup_json.py [--watch SECONDS] [--dry-run]
  --watch N   repeat every N seconds, for example next to a `lake build`; stop with Ctrl-C
  --dry-run   only report what would be deleted
"""
import argparse
import os
import time

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))


def build_dirs():
    """The project's build directory and those of its packages."""
    dirs = [os.path.join(REPO, '.lake', 'build')]
    packages = os.path.join(REPO, '.lake', 'packages')
    if os.path.isdir(packages):
        for p in sorted(os.listdir(packages)):
            dirs.append(os.path.join(packages, p, '.lake', 'build'))
    return [d for d in dirs if os.path.isdir(os.path.join(d, 'ir'))]


def prune(dry_run):
    """Delete (or count) every spent setup file; return (files, bytes, kept)."""
    n = size = kept = 0
    for build in build_dirs():
        ir = os.path.join(build, 'ir')
        lib = os.path.join(build, 'lib', 'lean')
        for dp, _, fn in os.walk(ir):
            for f in fn:
                if not f.endswith('.setup.json'):
                    continue
                setup = os.path.join(dp, f)
                rel = os.path.relpath(setup, ir)[:-len('.setup.json')]
                trace = os.path.join(lib, rel + '.trace')
                try:
                    st = os.stat(setup)
                    if os.stat(trace).st_mtime < st.st_mtime:
                        kept += 1
                        continue
                except FileNotFoundError:
                    kept += 1
                    continue
                if not dry_run:
                    try:
                        # Lake may have rewritten the file since the check: keep it then.
                        if os.stat(setup).st_mtime != st.st_mtime:
                            kept += 1
                            continue
                        os.remove(setup)
                    except FileNotFoundError:
                        continue
                n += 1
                size += st.st_size
    return n, size, kept


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--watch', type=float, metavar='SECONDS')
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()
    verb = 'would delete' if args.dry_run else 'deleted'
    while True:
        n, size, kept = prune(args.dry_run)
        stamp = time.strftime('%H:%M:%S')
        print(f'{stamp} {verb} {n} setup files ({size / 1e9:.2f} GB); kept {kept}', flush=True)
        if not args.watch:
            break
        time.sleep(args.watch)


if __name__ == '__main__':
    main()
