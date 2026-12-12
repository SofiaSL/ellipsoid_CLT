#!/bin/bash
set -e
for d in 8 12 16 20; do
  n=40; [ $d -eq 20 ] && n=24
  for a in -1 0 1; do
    s=$((1000*d + 100*(a+1)))
    OMP_NUM_THREADS=1 python3 radial_dual.py $d $a $n 4 $s rd_d${d}_a${a}.json
    echo "done d=$d a=$a $(date +%T)"
  done
done
