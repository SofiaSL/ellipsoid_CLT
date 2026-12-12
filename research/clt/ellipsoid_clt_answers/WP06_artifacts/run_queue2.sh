#!/bin/bash
cd "$(dirname "$0")"
python3 run_profile.py data/profile_d48_alpha0.jsonl --d 48 --alpha 0.0 --n 300 --dr-check 2 --time-limit 3000 --tag p2 > data/log_d48_a0.txt 2>&1
python3 run_profile.py data/profile_d64_alpha0.jsonl --d 64 --alpha 0.0 --n 150 --time-limit 3000 --tag p2 > data/log_d64_a0.txt 2>&1
python3 tolerance_study.py 12,24,32 30 > tolerance_log.txt 2>&1
python3 whitening_study.py 8,16,24,32 60 > whitening_log.txt 2>&1
python3 radial_study.py > radial_log.txt 2>&1
echo QUEUE2_DONE > data/queue2_done.txt
