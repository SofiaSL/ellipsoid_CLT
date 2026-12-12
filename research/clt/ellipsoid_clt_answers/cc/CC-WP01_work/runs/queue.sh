#!/bin/bash
cd "$(dirname "$0")/.."
python3 prefix_threshold.py runs/N_H_d32.jsonl 32 150 H 12 > runs/log_H32.txt 2>&1
python3 prefix_threshold.py runs/N_R_d48.jsonl 48 200 R 12 > runs/log_R48.txt 2>&1
python3 prefix_threshold.py runs/N_R_d64.jsonl 64 160 R 12 > runs/log_R64.txt 2>&1
python3 prefix_threshold.py runs/N_H_d48.jsonl 48 100 H 12 > runs/log_H48.txt 2>&1
python3 prefix_threshold.py runs/N_R_d96.jsonl 96 48 R 12 > runs/log_R96.txt 2>&1
echo done > runs/queue_done
