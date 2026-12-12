#!/bin/bash
for d in 24; do for a in -1 0 1; do s=$((1000*d+100*(a+1))); OMP_NUM_THREADS=1 python3 radial_dual.py $d $a 16 3 $s rd_d${d}_a${a}.json; echo "rd d=$d a=$a $(date +%T)"; done; done
for d in 8 12 16 20 24; do s=$((7000+1000*d)); n=200; [ $d -ge 20 ] && n=100; OMP_NUM_THREADS=1 python3 increment.py $d 0 $n $s inc_d${d}.json; echo "inc d=$d $(date +%T)"; done
