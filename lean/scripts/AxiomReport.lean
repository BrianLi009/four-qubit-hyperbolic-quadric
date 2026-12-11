/-
Axioms of the main theorems. Run from `lean/` after `lake build`:
  lake env lean scripts/AxiomReport.lean
Every line must list only propext, Classical.choice and Quot.sound (no sorryAx, no Lean.ofReduceBool).
-/
import QuadricDegree

#print axioms Contextuality.Pauli.Q8Plus.degree_eq_315
#print axioms Contextuality.Pauli.Q8Plus.le_numViolated
#print axioms Contextuality.Pauli.Q8Plus.witness_check
#print axioms Contextuality.Pauli.Q8Plus.contexts_length
#print axioms Contextuality.Pauli.context_product
#print axioms Contextuality.Pauli.pauliMat_mul
#print axioms Contextuality.Pauli.degree_hyperbolic
#print axioms Contextuality.Pauli.numViolated_pull
#print axioms Contextuality.Pauli.card_hyperbolic
#print axioms Contextuality.Pauli.degree_eq_of_type
#print axioms Contextuality.Pauli.degree_elliptic_le
#print axioms Contextuality.Pauli.degreeW_le
#print axioms Contextuality.Pauli.sum_elliptic
#print axioms Contextuality.Pauli.degree_elliptic_eq
#print axioms Contextuality.Pauli.degreeW_eq
#print axioms Contextuality.Pauli.mermin
#print axioms Contextuality.Pauli.three_le_sylvester
#print axioms Contextuality.Pauli.three_le_exampleDoily
#print axioms Contextuality.Pauli.Q8Plus.ruling_of_optimal
#print axioms Contextuality.Pauli.Q8Plus.optimal_of_three
#print axioms Contextuality.Pauli.degreeS_resign
#print axioms Contextuality.Pauli.sylvester_anticommute
#print axioms Contextuality.Pauli.three_le_doily_of_nondegenerate
#print axioms Contextuality.Pauli.ellipticLowerBound_of_section
#print axioms Contextuality.Pauli.ellipticLowerBound_of_hyperplane
#print axioms Contextuality.Pauli.numViolated_gauge
