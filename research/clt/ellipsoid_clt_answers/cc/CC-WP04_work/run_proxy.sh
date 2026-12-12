#!/bin/bash
cd "$(dirname "$0")"
for d in 8 16 32 64; do for s in 1 2 3 4 5 6 7 8; do N=4000; [ $d -ge 64 ] && N=2000; echo "$d $N $s P"; done; done | \
 xargs -P 4 -L 1 bash -c 'OMP_NUM_THREADS=1 python3 -I section_statdim_cc.py $0 $1 $2 $3 >> data/sd_d$0_$3.jsonl'
