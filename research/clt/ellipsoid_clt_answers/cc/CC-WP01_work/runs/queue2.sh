#!/bin/bash
cd "$(dirname "$0")/.."
python3 prefix_threshold.py runs/N_H_d48.jsonl 48 100 H 12 > runs/log_H48.txt 2>&1
python3 prefix_threshold.py runs/N_R_d96.jsonl 96 24 R 12 > runs/log_R96.txt 2>&1
python3 b_proxy.py runs/B_d32.jsonl 32 200 0.0 12 > runs/log_B32.txt 2>&1
python3 b_proxy.py runs/B_d64.jsonl 64 96 0.0 12 > runs/log_B64.txt 2>&1
echo done > runs/queue2_done
