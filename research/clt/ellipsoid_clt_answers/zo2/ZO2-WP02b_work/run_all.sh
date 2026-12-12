#!/bin/bash
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
(python3 drift_diag.py 6 30 4 0 1.0 11 > log6.txt 2>&1; python3 drift_diag.py 10 12 4 0 1.0 13 > log10.txt 2>&1) &
(python3 drift_diag.py 8 20 4 0 1.0 12 > log8.txt 2>&1; python3 drift_diag.py 12 8 4 0 1.0 14 > log12.txt 2>&1) &
wait
