/-
Released under the MIT license (see LICENSE).
-/
import QuadricDegree.Basic

/-!
# The whole four-qubit space `W(7,2)`: contexts and contextuality degree

The contexts of `W(7,2)` are all lines of the symplectic polar space: the triples `{a, b, a + b}` of
nonzero vectors with `B(a, b) = 0`, that is of pairwise commuting Pauli observables. Each is listed
once, as `(a, b)` with `a < b < a ^^^ b`. There are `5355` of them (`WholeSpace.contexts_length`).
-/

namespace Contextuality.Pauli

/-- `(a, b)` is a context of `W(7,2)`, in its normal form `a < b < a ^^^ b`. -/
def IsContextW (t : ℕ × ℕ) : Prop :=
  t.1 < t.2 ∧ t.2 < t.1 ^^^ t.2 ∧ 0 < t.1 ∧ t.2 < 256 ∧ symp t.1 t.2 = false

instance (t : ℕ × ℕ) : Decidable (IsContextW t) := by unfold IsContextW; infer_instance

/-- All contexts of `W(7,2)`, each once, in lexicographic order. -/
def contextsW : List (ℕ × ℕ) :=
  (List.range 256).flatMap fun a => ((List.range 256).map fun b => (a, b)).filter (IsContextW ·)

/-- The number of contexts of `W(7,2)` violated by the assignment `x`. -/
def numViolatedW (x : ℕ → ZMod 2) : ℕ := (contextsW.filter (Violated x ·)).length

/-- The contextuality degree of `W(7,2)`. -/
noncomputable def degreeW : ℕ := sInf (Set.range numViolatedW)

end Contextuality.Pauli
