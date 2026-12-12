#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
( for ai in 0 1 2; do python3 qpath.py runs_d8.jsonl 8 $ai 0 16 bridge; done
  for ai in 0 1 2; do python3 qpath.py runs_d12.jsonl 12 $ai 0 16 bridge; done ) &
( for ai in 0 1 2; do python3 qpath.py runs_d16.jsonl 16 $ai 0 12; done
  for ai in 0 1 2; do python3 qpath.py runs_d20.jsonl 20 $ai 0 8; done ) &
wait
echo done > run.done
