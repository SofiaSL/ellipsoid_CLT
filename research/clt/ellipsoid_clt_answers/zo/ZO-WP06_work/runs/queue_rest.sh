#!/bin/bash
cd "$(dirname "$0")/.."
while pgrep -f "hazard_study.py runs/hazard_d16_t2_a2" > /dev/null; do sleep 10; done
python3 hazard_study.py runs/hazard_d24_t0_a0.jsonl 24 0 0 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t0_a1.jsonl 24 0 1 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t0_a2.jsonl 24 0 2 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t1_a0.jsonl 24 1 0 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t1_a1.jsonl 24 1 1 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t1_a2.jsonl 24 1 2 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t2_a0.jsonl 24 2 0 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t2_a1.jsonl 24 2 1 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d24_t2_a2.jsonl 24 2 2 2000 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d32_t0_a1.jsonl 32 0 1 1200 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d32_t1_a1.jsonl 32 1 1 1200 8 12 >> runs/log_hazard.txt 2>&1
python3 hazard_study.py runs/hazard_d32_t2_a1.jsonl 32 2 1 1200 8 12 >> runs/log_hazard.txt 2>&1
echo done > runs/hazard_done
python3 prefix_threshold.py runs/N_R_d24.jsonl 24 600 R 12 > runs/log_N_R24.txt 2>&1
python3 prefix_threshold.py runs/N_H_d24.jsonl 24 600 H 12 > runs/log_N_H24.txt 2>&1
python3 prefix_threshold.py runs/N_R_d32.jsonl 32 400 R 12 > runs/log_N_R32.txt 2>&1
python3 prefix_threshold.py runs/N_H_d32.jsonl 32 300 H 12 > runs/log_N_H32.txt 2>&1
python3 prefix_threshold.py runs/N_R_d48.jsonl 48 200 R 12 > runs/log_N_R48.txt 2>&1
python3 endpoint.py runs/endpoint_d12_a0.jsonl 12 0 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d12_a1.jsonl 12 1 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d12_a2.jsonl 12 2 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d16_a0.jsonl 16 0 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d16_a1.jsonl 16 1 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d16_a2.jsonl 16 2 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d24_a0.jsonl 24 0 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d24_a1.jsonl 24 1 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d24_a2.jsonl 24 2 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d32_a0.jsonl 32 0 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d32_a1.jsonl 32 1 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d32_a2.jsonl 32 2 24 16 12 >> runs/log_endpoint.txt 2>&1
python3 endpoint.py runs/endpoint_d48_a1.jsonl 48 1 16 12 12 >> runs/log_endpoint.txt 2>&1
echo done > runs/q23_done
