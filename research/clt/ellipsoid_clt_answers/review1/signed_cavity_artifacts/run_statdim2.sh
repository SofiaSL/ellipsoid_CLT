#!/bin/bash
# extra eps_d seeds at d=48,64 (seeds 11-13), 6 workers
cd "$(dirname "$0")"
for d in 48 64; do for s in 11 12 13; do for mode in Q Q0; do echo "$d 2500 $s $mode"; done; done; done | \
 xargs -P 6 -L 1 bash -c 'OMP_NUM_THREADS=1 python3 -I section_statdim.py $0 $1 $2 $3 >> data/statdim/sd_d$0_$3.jsonl'
