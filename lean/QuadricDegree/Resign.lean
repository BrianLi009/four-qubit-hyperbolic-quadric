/-
Released under the MIT license (see LICENSE).
-/
import QuadricDegree.Transport

/-!
# Re-signing

Replacing the observable `P(p)` by `-P(p)` toggles the sign of every context through `p`. The lemma
"Re-signing" of the paper says that this does not change the contextuality degree: the assignment
that differs from `x` at `p` only violates, after the replacement, exactly the contexts that `x`
violates before it.

To state it we let the signs be an arbitrary function `s` of the context, as they are after a
re-signing. `ViolatedS s x t` is violation with respect to `s`, and `Violated x t` is the case
`s t = negBit t.1 t.2` of the Pauli signs (`violatedS_negBit`).
-/

namespace Contextuality.Pauli

/-- Violation of the context `t` with respect to an arbitrary sign function `s`. -/
def ViolatedS (s : ℕ × ℕ → ZMod 2) (x : ℕ → ZMod 2) (t : ℕ × ℕ) : Prop :=
  x t.1 + x t.2 + x (t.1 ^^^ t.2) ≠ s t

instance (s : ℕ × ℕ → ZMod 2) (x : ℕ → ZMod 2) (t : ℕ × ℕ) : Decidable (ViolatedS s x t) := by
  unfold ViolatedS; infer_instance

lemma violatedS_negBit (x : ℕ → ZMod 2) (t : ℕ × ℕ) :
    ViolatedS (fun t => negBit t.1 t.2) x t ↔ Violated x t := Iff.rfl

/-- The number of contexts of the list `C` violated by `x`, with respect to the signs `s`. -/
def numViolatedS (C : List (ℕ × ℕ)) (s : ℕ × ℕ → ZMod 2) (x : ℕ → ZMod 2) : ℕ :=
  (C.filter (ViolatedS s x ·)).length

/-- The contextuality degree of the list of contexts `C` with the signs `s`. -/
noncomputable def degreeS (C : List (ℕ × ℕ)) (s : ℕ × ℕ → ZMod 2) : ℕ :=
  sInf (Set.range (numViolatedS C s))

lemma degreeS_negBit (w : ℕ) : degreeS (contexts w) (fun t => negBit t.1 t.2) = degree w := rfl

/-- `1` if the point `p` lies on the context `t`. -/
def onLine (p : ℕ) (t : ℕ × ℕ) : ZMod 2 :=
  if p = t.1 ∨ p = t.2 ∨ p = t.1 ^^^ t.2 then 1 else 0

/-- The signs after replacing `P(p)` by `-P(p)`. -/
def resign (p : ℕ) (s : ℕ × ℕ → ZMod 2) : ℕ × ℕ → ZMod 2 := fun t => s t + onLine p t

/-- The assignment that differs from `x` at `p` only. -/
def flipAt (p : ℕ) (x : ℕ → ZMod 2) : ℕ → ZMod 2 := fun v => x v + if v = p then 1 else 0

/-- On a context with three distinct points, `flipAt p x` violates the re-signed context exactly
when `x` violates the original one. -/
theorem violatedS_resign (p : ℕ) (s : ℕ × ℕ → ZMod 2) (x : ℕ → ZMod 2) {t : ℕ × ℕ}
    (h12 : t.1 ≠ t.2) (h1 : t.1 ≠ 0) (h2 : t.2 ≠ 0) :
    ViolatedS (resign p s) (flipAt p x) t ↔ ViolatedS s x t := by
  obtain ⟨a, b⟩ := t
  have ha : a ≠ a ^^^ b := xor_ne_left h2
  have hb : b ≠ a ^^^ b := xor_ne_right h1
  have hab : a ≠ b := h12
  simp only [ViolatedS, resign, flipAt, onLine]
  generalize x a = X1
  generalize x b = X2
  generalize x (a ^^^ b) = X3
  generalize s (a, b) = S
  by_cases e1 : p = a
  · subst e1
    have n2 : ¬ b = p := fun h => hab h.symm
    have n3 : ¬ p ^^^ b = p := fun h => ha h.symm
    simp only [true_or, ite_true, n2, n3, ite_false]
    revert X1 X2 X3 S; decide
  · by_cases e2 : p = b
    · subst e2
      have n1 : ¬ a = p := hab
      have n3 : ¬ a ^^^ p = p := fun h => hb h.symm
      simp only [e1, true_or, or_true, ite_true, n1, n3, ite_false]
      revert X1 X2 X3 S; decide
    · by_cases e3 : p = a ^^^ b
      · subst e3
        have n1 : ¬ a = a ^^^ b := ha
        have n2 : ¬ b = a ^^^ b := hb
        simp only [e1, e2, or_true, ite_true, n1, n2, ite_false]
        revert X1 X2 X3 S; decide
      · have n1 : ¬ a = p := fun h => e1 h.symm
        have n2 : ¬ b = p := fun h => e2 h.symm
        have n3 : ¬ a ^^^ b = p := fun h => e3 h.symm
        simp only [e1, e2, e3, or_self, ite_false, n1, n2, n3]
        revert X1 X2 X3 S; decide

lemma flipAt_flipAt (p : ℕ) (x : ℕ → ZMod 2) : flipAt p (flipAt p x) = x := by
  funext v
  simp only [flipAt]
  generalize x v = X
  by_cases h : v = p
  · simp only [h, ite_true]; revert X; decide
  · simp only [h, ite_false]; revert X; decide

/-- **Re-signing.** If the three points of every context of `C` are distinct, replacing `P(p)` by
`-P(p)` does not change the number of contexts violated by corresponding assignments, hence it does
not change the contextuality degree. -/
theorem numViolatedS_resign (p : ℕ) (C : List (ℕ × ℕ)) (s : ℕ × ℕ → ZMod 2) (x : ℕ → ZMod 2)
    (hC : ∀ t ∈ C, t.1 ≠ t.2 ∧ t.1 ≠ 0 ∧ t.2 ≠ 0) :
    numViolatedS C (resign p s) (flipAt p x) = numViolatedS C s x := by
  unfold numViolatedS
  congr 1
  apply List.filter_congr
  intro t ht
  obtain ⟨h12, h1, h2⟩ := hC t ht
  simp only [decide_eq_decide]
  exact violatedS_resign p s x h12 h1 h2

theorem degreeS_resign (p : ℕ) (C : List (ℕ × ℕ)) (s : ℕ × ℕ → ZMod 2)
    (hC : ∀ t ∈ C, t.1 ≠ t.2 ∧ t.1 ≠ 0 ∧ t.2 ≠ 0) :
    degreeS C (resign p s) = degreeS C s := by
  have hr : Set.range (numViolatedS C (resign p s)) = Set.range (numViolatedS C s) := by
    apply Set.eq_of_subset_of_subset
    · rintro n ⟨y, rfl⟩
      exact ⟨flipAt p y, by rw [← numViolatedS_resign p C s (flipAt p y) hC, flipAt_flipAt]⟩
    · rintro n ⟨x, rfl⟩
      exact ⟨flipAt p x, numViolatedS_resign p C s x hC⟩
  rw [degreeS, degreeS, hr]

/-- The contexts of a quadric have three distinct points, so re-signing applies to them. -/
lemma contexts_distinct (w : ℕ) : ∀ t ∈ contexts w, t.1 ≠ t.2 ∧ t.1 ≠ 0 ∧ t.2 ≠ 0 := by
  intro t ht
  have h := mem_contexts.1 ht
  have h1 : t.1 < t.2 := h.1
  have h2 : 0 < t.1 := h.2.2.1.1
  exact ⟨by omega, by omega, by omega⟩

/-- Re-signing any observable of a quadric does not change its contextuality degree. -/
theorem degree_resign (p w : ℕ) :
    degreeS (contexts w) (resign p fun t => negBit t.1 t.2) = degree w := by
  rw [degreeS_resign p _ _ (contexts_distinct w), degreeS_negBit]

end Contextuality.Pauli
