#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
( for a in -1 0 1; do python3 proj_diag.py 8 $a 12 100 pd_d8_a$a.json; python3 proj_diag.py 16 $a 10 300 pd_d16_a$a.json; python3 proj_diag.py 24 $a 6 500 pd_d24_a$a.json; done ) > runA.log 2>&1 &
( for a in -1 0 1; do python3 proj_diag.py 12 $a 12 200 pd_d12_a$a.json; python3 proj_diag.py 20 $a 8 400 pd_d20_a$a.json; done ) > runB.log 2>&1 &
wait
