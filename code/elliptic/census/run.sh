#!/bin/sh
# Second proof of deg Q-(7,2) >= 315: the section census of B. W. Jonah (doi:10.5281/zenodo.23510634),
# re-implemented from the definitions.  About 5 minutes; needs a C compiler, numpy and cvxpy (with Clarabel).
#   facts.py, prep.py      the signed quadric, its 136 sections, the symmetries, the ordering of the section S0
#   level1.c               all 2^25 gauge classes on the hyperplane H0 of S0: 18,752 with at most 21 violated lines
#   level1_orbits.py       their 18 orbits under the stabiliser
#   level2.c               for each of the 18, all 2^31 completions, unpruned: 34,224 carriers with n <= 92
#   level3.c               closure under 64 transvections and 128 gauges: 42 orbits, 17,652,160 classes
#   level4*.py             a completion bound for each of the 42 representatives, as an exact rational certificate
#   export_cert.py         certificate.json, the only file the checker in check/ reads
# At most two processes run at a time.
set -e
cd "$(dirname "$0")"
python3 facts.py > facts.log
python3 prep.py > prep.log
cc -O3 -o level1 level1.c
./level1 > level1.out 2> level1.log
python3 level1_orbits.py > level1_orbits.log
cc -O3 -o level2 level2.c
for pair in "0 1" "2 3"; do
    for w in $pair; do nice -n 10 ./level2 $w 4 2> level2_$w.log & done
    wait
done
cc -O3 -o level3 level3.c
./level3 > level3_reps.txt 2> level3.log
python3 level4.py > level4.log
python3 level4_sdp.py >> level4.log
python3 level4_tri.py >> level4.log
python3 level4_cert.py > level4_cert.log
tail -1 level4_cert.log
python3 export_cert.py
