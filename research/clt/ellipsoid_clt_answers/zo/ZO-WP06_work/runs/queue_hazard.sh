#!/bin/bash
cd "$(dirname "$0")/.."
python3 hazard_study.py runs/hazard_d12_t0_a0.jsonl 12 0 0 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d12_t0_a1.jsonl 12 0 1 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d12_t0_a2.jsonl 12 0 2 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d12_t1_a0.jsonl 12 1 0 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d12_t1_a1.jsonl 12 1 1 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d12_t1_a2.jsonl 12 1 2 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d12_t2_a0.jsonl 12 2 0 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d12_t2_a1.jsonl 12 2 1 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d12_t2_a2.jsonl 12 2 2 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d16_t0_a0.jsonl 16 0 0 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d16_t0_a1.jsonl 16 0 1 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d16_t0_a2.jsonl 16 0 2 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d16_t1_a0.jsonl 16 1 0 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d16_t1_a1.jsonl 16 1 1 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d16_t1_a2.jsonl 16 1 2 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d16_t2_a0.jsonl 16 2 0 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d16_t2_a1.jsonl 16 2 1 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d16_t2_a2.jsonl 16 2 2 6000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t0_a0.jsonl 24 0 0 3000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t0_a1.jsonl 24 0 1 3000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t0_a2.jsonl 24 0 2 3000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t1_a0.jsonl 24 1 0 3000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t1_a1.jsonl 24 1 1 3000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t1_a2.jsonl 24 1 2 3000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t2_a0.jsonl 24 2 0 3000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t2_a1.jsonl 24 2 1 3000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t2_a2.jsonl 24 2 2 3000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d32_t0_a1.jsonl 32 0 1 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d32_t1_a1.jsonl 32 1 1 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d32_t2_a1.jsonl 32 2 1 2000 8 12 >> runs/log_hazard.txt 2>&1
echo done > runs/hazard_done
