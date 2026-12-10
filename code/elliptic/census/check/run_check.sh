#!/bin/sh
# Checker of the census proof of deg Q-(7,2) >= 315.  Reads only ../certificate.json (written by ../run.sh) and
# shares no code with the search: everything is rebuilt from the 2x2 Pauli matrices.  About 2 minutes.
#   check_setup.py   the reduction (sections, Clifford symmetries, hyperplanes, gauge), the witness; writes setup.txt
#   check_census.c   the census again, with another hyperplane, frame and enumeration; coverage by the 42 carriers
#   check_cert.py    the 42 completion certificates, in exact rational arithmetic
# Needs a C compiler and numpy.  Set CORES to change the number of parallel processes (default 2).
cd "$(dirname "$0")"
CORES=${CORES:-2}
(
    set -e
    rm -f l2_*.bin l2_*.log
    echo "== check_setup.py"
    python3 check_setup.py ../certificate.json setup.txt
    cc -O3 -o check_census check_census.c
    echo "== check_census level1"
    ./check_census setup.txt level1 reps.txt
    echo "== check_census level2"
    k=0
    while [ $k -lt "$CORES" ]; do
        nice -n 10 ./check_census setup.txt level2 reps.txt $k "$CORES" l2_$k.bin > l2_$k.log &
        k=$((k + 1))
    done
    wait
    cat l2_*.log | sort -k4,4n
    echo "== check_census final"
    ./check_census setup.txt final reps.txt l2_*.bin
    echo "== check_cert.py"
    python3 check_cert.py ../certificate.json
    echo "== certificate file (SHA-256)"
    shasum -a 256 ../certificate.json | cut -d' ' -f1
    echo "CHECKED: every assignment of Q-(7,2) violates at least 315 lines"
) > check.log 2>&1
status=$?
cat check.log
exit $status
