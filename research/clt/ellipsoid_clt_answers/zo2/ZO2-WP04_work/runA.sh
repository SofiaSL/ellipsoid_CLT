#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")" || exit 1
for ti in 0 1 2 3 4 5 6; do python3 hazard_A.py runs/A_d12_t$ti.jsonl 12 $ti 0 4000 8 6 >> runs/log_A.txt 2>&1; done
for ti in 0 1 2 3 4 5 6; do python3 hazard_A.py runs/A_d16_t$ti.jsonl 16 $ti 0 3000 8 6 >> runs/log_A.txt 2>&1; done
for ti in 0 1 2 3 4 5 6; do python3 hazard_A.py runs/A_d24_t$ti.jsonl 24 $ti 0 1200 8 6 >> runs/log_A.txt 2>&1; done
for ti in 0 2 3 4; do python3 hazard_A.py runs/A_d32_t$ti.jsonl 32 $ti 0 800 8 6 >> runs/log_A.txt 2>&1; done
echo ALLDONE > runs/A_done
