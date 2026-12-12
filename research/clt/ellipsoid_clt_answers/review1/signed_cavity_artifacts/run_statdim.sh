#!/bin/bash
# eps_d Monte Carlo: d N seed mode ; 8 seeds per (d,mode)
cd "$(dirname "$0")"
for d in 6 8 12 16 24 32 48 64; do for s in 1 2 3 4 5 6 7 8; do
  N=4000; [ $d -ge 48 ] && N=2500
  echo "$d $N $s Q"; echo "$d $N $s Q0"; done; done | \
 xargs -P ${NPROC:-2} -L 1 bash -c 'OMP_NUM_THREADS=1 python3 -I section_statdim.py $0 $1 $2 $3 >> data/statdim/sd_d$0_$3.jsonl'
