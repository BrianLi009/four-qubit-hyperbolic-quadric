# Prototype of the census checker (unverified)

This folder is a feasibility test for a formal proof of the lower bound `315 ≤ degree 17` for the elliptic quadric.
It is **not** part of the Lean proof and nothing here is verified.

`QuadricDegree/Hyperplane.lean` reduces the lower bound to the assignments with at most 21 violated contexts in one
hyperplane of one section, and at most 92 in that section. What remains is an enumeration (the section census of the
paper) and 42 positive-definiteness certificates. The enumeration is too large for the Lean kernel, so it has to be a
Lean program that is proved correct and then run as compiled code (`native_decide`), which adds the compiler to the
trusted base.

The prototype answers two questions.

- **Is compiled Lean fast enough?** `Main.lean` runs the two stages of the census without any proof.
  Stage 1 enumerates the 2^25 classes of assignments of the hyperplane and finds 18 752 with at most 21 violated
  contexts, as in the paper. Stage 2 enumerates completions to the section; 2^26 of them take 3.3 s on a laptop, so
  the 18 · 2^31 completions of the census take about half an hour on one core.
- **Can a theorem use the compiled code?** `ProtoThm.lean` proves `stage1Count = 18752` by `native_decide`, with the
  enumeration in a precompiled module (`ProtoCheck.lean`). The build takes under a second. `#print axioms` then lists
  one extra axiom for the compiled evaluation.

```shell
python gen.py                      # writes ProtoData.lean
lake build                         # builds the executable and the theorem
./.lake/build/bin/proto 26         # stage 1, then 2^26 steps of stage 2
```

The plan for the verified checker is in the last chapter of the blueprint.
