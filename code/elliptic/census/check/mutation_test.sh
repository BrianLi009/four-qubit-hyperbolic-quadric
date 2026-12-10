#!/bin/sh
# Fault injection for the checker.  Run after run_check.sh (it uses reps.txt, l2_*.bin and check_census from that run).
# Each of eight corrupted copies of ../certificate.json must be rejected by one of the three parts of the checker.
cd "$(dirname "$0")"
T=$(mktemp -d)
python3 - "$T" <<'PY'
import copy, json, sys
from fractions import Fraction
T = sys.argv[1]
c = json.load(open("../certificate.json"))
def write(name, m): json.dump(m, open(f"{T}/{name}.json", "w"))
m = copy.deepcopy(c); del m["reps"][30]; write("1_removed_representative", m)
m = copy.deepcopy(c); r = m["reps"][5]; r["carrier"] = ("1" if r["carrier"][0] == "0" else "0") + r["carrier"][1:]; write("2_altered_representative", m)
m = copy.deepcopy(c); m["reps"][9] = copy.deepcopy(m["reps"][0]); write("3_repeated_representative", m)
m = copy.deepcopy(c); m["reps"][20]["orbit_size"] += 1; write("4_wrong_orbit_size", m)
m = copy.deepcopy(c); r = m["reps"][0]; r["d"][3] = str(Fraction(r["d"][3]) - Fraction(1, 100)); write("5_decreased_diagonal_entry", m)
m = copy.deepcopy(c); r = m["reps"][9]; r["u"][0] = str(-Fraction(r["u"][0]) - 1); write("6_negative_multiplier", m)
m = copy.deepcopy(c); r = m["reps"][9]; r["cuts"][0][3] = -r["cuts"][0][3]; write("7_triangle_with_wrong_signs", m)
m = copy.deepcopy(c); m["witness_minus"] = m["witness_minus"][1:]; write("8_altered_witness", m)
PY
status=0
for f in "$T"/*.json; do
    m=$(basename "$f" .json)
    if ! python3 check_setup.py "$f" "$T/setup.txt" > /dev/null 2>&1; then by=check_setup.py
    elif ! ./check_census "$T/setup.txt" final reps.txt l2_*.bin > /dev/null 2>&1; then by=check_census
    elif ! python3 check_cert.py "$f" > /dev/null 2>&1; then by=check_cert.py
    else by=NOTHING; status=1; fi
    echo "$m: rejected by $by"
done
rm -rf "$T"
[ $status -eq 0 ] && echo "ALL 8 FAULTS REJECTED"
exit $status
