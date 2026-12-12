#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")" || exit 1
python3 mixture_threshold.py runs/B_d12.jsonl 12 3000 6 > runs/log_B12.txt 2>&1
python3 mixture_threshold.py runs/B_d16.jsonl 16 2000 6 > runs/log_B16.txt 2>&1
python3 mixture_threshold.py runs/B_d24.jsonl 24 1000 6 > runs/log_B24.txt 2>&1
python3 mixture_threshold.py runs/B_d32.jsonl 32 1000 6 > runs/log_B32.txt 2>&1
python3 mixture_threshold.py runs/B_d40.jsonl 40 300 6 > runs/log_B40.txt 2>&1
echo ALLDONE > runs/B_done
