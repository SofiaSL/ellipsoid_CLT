#!/bin/bash
# Queue of hazard jobs: d theta ncav seed ; K=20 insertions of each kind per feasible cavity, alpha=0.
# PY must point to a python with numpy, scipy, clarabel.
PY=${PY:-python3}
cd "$(dirname "$0")"
jobs() {
 for s in 1 2 3 4 5 6 7 8; do
  for th in 0 0.25 0.5 0.75 1; do echo "6 $th 500 $s"; echo "8 $th 400 $s"; done
 done
 for s in 1 2 3 4 5 6 7 8; do
  for th in 0 0.25 0.5 0.75 1; do echo "10 $th 250 $s"; echo "12 $th 200 $s"; done
  for th in 0 0.5 1; do echo "16 $th 100 $s"; done
 done
}
jobs | xargs -P ${NPROC:-6} -L 1 bash -c 'OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 '"$PY"' -I hazard_sdp.py $0 0 $1 $2 20 $3 > data/hazard/h_d$0_th$1_s$3.jsonl'
