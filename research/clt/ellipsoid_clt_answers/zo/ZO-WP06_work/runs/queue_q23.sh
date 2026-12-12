#!/bin/bash
cd "$(dirname "$0")/.."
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
