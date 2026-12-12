#!/bin/bash
# sequential queue after the d<=48 profile (see README section in answer JSON)
cd "$(dirname "$0")"
while pgrep -f "run_profile.py data/profile_d48.jsonl" > /dev/null; do sleep 20; done
python3 run_profile.py data/profile_d64.jsonl --d 64 --alpha 0.0 --n 500 --ipm-check 0 --dr-check 3 --time-limit 3000 --tag p1 > data/log_d64.txt 2>&1
python3 run_profile.py data/profile_d96.jsonl --d 96 --alpha 0.0 --n 100 --dr-check 0 --time-limit 5000 --tag p1 > data/log_d96.txt 2>&1
python3 whitening_study.py 8,12,16,24,32 100 > whitening_log.txt 2>&1
python3 radial_study.py > radial_log.txt 2>&1
python3 tolerance_study.py 12,24,32,48 60 > tolerance_log.txt 2>&1
python3 run_profile.py data/profile_d64_pm.jsonl --d 64 --alpha -0.5 0.5 --n 200 --time-limit 3000 --tag p1 > data/log_d64_pm.txt 2>&1
echo QUEUE_DONE > data/queue_done.txt
