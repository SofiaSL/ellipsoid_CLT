for a in "8 0 3000" "8 1 3000" "8 -1 3000" "12 0 1000" "12 1 800" "12 -1 800" "16 0 400" "16 1 200" "16 -1 200"; do
 s=$(date +%s); OMP_NUM_THREADS=1 python3 closure_mc.py $a > /dev/null 2>>mc.err; echo "$a done $(( $(date +%s)-s ))s"; done; echo ALLDONE
