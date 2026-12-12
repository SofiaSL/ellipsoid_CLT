#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
for spec in "8 0 400" "12 0 400" "16 0 300" "20 0 200" "16 -2 200" "16 2 200" "24 0 160" "24 -2 100" "24 2 100" "32 0 60"; do
 set -- $spec; s=$((50000+1000*$1+100*($2+3)))
 python3 deletion_check.py $1 $2 $3 $s del_d$1_a$2.json; echo "done $spec $(date +%T)"
done
