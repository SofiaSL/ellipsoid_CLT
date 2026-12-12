#!/bin/bash
PY="${PY:-python3}"
cd "$(dirname "$0")" || exit 1
echo "start diag $(date)"
$PY run_bias.py 16 3000 0 ZWP diag_d16.jsonl 2
$PY run_bias.py 24 2000 0 ZWP diag_d24.jsonl 2
$PY run_bias.py 32 800 0 ZWP diag_d32.jsonl 2
echo "start seq $(date)"
for dn in 8:2000 12:2000 16:1500 24:800 32:400; do d=${dn%%:*}; n=${dn##*:}; $PY run_seq.py $d $n RH seq_d$d.jsonl 3; done
echo "start duality $(date)"
OMP_NUM_THREADS=1 $PY duality_small_d.py > duality_small_d.out 2>&1
echo "start large $(date)"
$PY run_bias.py 40 800 0 RH mc_d40.jsonl 4
$PY run_bias.py 48 500 0 RH mc_d48.jsonl 4
echo "done $(date)"
