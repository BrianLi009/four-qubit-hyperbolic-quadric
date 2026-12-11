/-
Released under the MIT license (see LICENSE).
-/
import QuadricDegree.Sylvester

/-!
# Non-collinear points of a doily anticommute

`three_le_sylvester` assumes that the observables of two duads with a common element anticommute
(`h2`). In the paper this is the lemma on non-collinear points of a grid, and it follows from the
axiom of a generalised quadrangle. `sylvester_anticommute` proves it from a weaker and more natural
hypothesis: **no observable of the doily commutes with all the others** (`hnd`). This holds for a
doily of a quadric, because the quadric is nondegenerate on the five-dimensional space spanned by
the doily, so the radical of that space contains no point of the quadric.

The proof is the argument of the paper. If the observables of two duads `ij`, `ik` with a common
element commuted, then `f ij` would commute with two points of each line through `f ik`, hence with
the third; repeating this, `f ij` commutes with all fifteen observables.

`three_le_doily_of_nondegenerate` combines the two results: a nondegenerate doily in Sylvester's
labelling has contextuality degree at least three.
-/

namespace Contextuality.Pauli

/-- Rearrangements of six distinct elements used below. -/
lemma nodup6 : ∀ i j k l m n : Fin 6, [i, j, k, l, m, n].Nodup →
    [i, k, m, n, j, l].Nodup ∧ [i, j, m, n, k, l].Nodup ∧ [i, j, k, m, l, n].Nodup ∧
      [i, j, k, n, l, m].Nodup ∧ [j, i, l, k, m, n].Nodup ∧ [j, i, m, k, l, n].Nodup ∧
      [i, j, m, k, l, n].Nodup ∧ [i, j, k, l, m, n].Nodup ∧ [i, j, k, m, l, n].Nodup ∧
      [i, j, k, n, l, m].Nodup ∧ [i, j, l, m, k, n].Nodup ∧ [i, j, l, n, k, m].Nodup ∧
      [i, j, m, n, k, l].Nodup ∧ [j, i, l, m, k, n].Nodup ∧ [j, i, l, n, k, m].Nodup ∧
      [j, i, m, l, k, n].Nodup := by
  decide +kernel

/-- Three distinct elements of `Fin 6` can be completed to a list of all six. -/
lemma complete6 : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    ∃ l m n : Fin 6, [i, j, k, l, m, n].Nodup := by
  decide +kernel

/-- Six distinct elements of `Fin 6` are all of them. -/
lemma cover6 : ∀ i j k l m n : Fin 6, [i, j, k, l, m, n].Nodup →
    ∀ a : Fin 6, a = i ∨ a = j ∨ a = k ∨ a = l ∨ a = m ∨ a = n := by
  decide +kernel

/-- One step of the propagation: if `f ij` commutes with `f ik`, it commutes with `f jl`, because
it commutes with the two other points `f ik`, `f mn` of the line `{ik, jl, mn}`. -/
lemma commute_step (f : Fin 6 → Fin 6 → ℕ) (hsym : ∀ i j, f i j = f j i)
    (h1 : ∀ i j k l m n : Fin 6, [i, j, k, l, m, n].Nodup →
      f i j ^^^ f k l = f m n ∧ symp (f i j) (f k l) = false)
    {i j k l m n : Fin 6} (hN : [i, j, k, l, m, n].Nodup)
    (h : symp (f i j) (f i k) = false) : symp (f j i) (f j l) = false := by
  obtain ⟨p1, p2, -⟩ := nodup6 i j k l m n hN
  rw [hsym j i, ← (h1 i k m n j l p1).1, symp_xor_right, h, (h1 i j m n k l p2).2]
  rfl

/-- **Non-collinear points anticommute.** In a doily in Sylvester's labelling in which no
observable commutes with all the others, the observables of two duads with a common element
anticommute. -/
theorem sylvester_anticommute (f : Fin 6 → Fin 6 → ℕ) (hsym : ∀ i j, f i j = f j i)
    (h1 : ∀ i j k l m n : Fin 6, [i, j, k, l, m, n].Nodup →
      f i j ^^^ f k l = f m n ∧ symp (f i j) (f k l) = false)
    (hnd : ∀ i j : Fin 6, i ≠ j → ∃ k l : Fin 6, k ≠ l ∧ symp (f i j) (f k l) = true) :
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → symp (f i j) (f i k) = true := by
  intro i j k hij hik hjk
  by_contra hne
  have hik0 : symp (f i j) (f i k) = false := by
    cases h : symp (f i j) (f i k)
    · rfl
    · exact absurd h hne
  obtain ⟨l, m, n, hN⟩ := complete6 i j k hij hik hjk
  obtain ⟨-, -, P3, P4, -, -, P7, P8, P9, P10, P11, P12, P13, P14, P15, P16⟩ := nodup6 i j k l m n hN
  -- `f ij` commutes with `f jl`, `f jm`, `f jn`
  have hjl := commute_step f hsym h1 hN hik0
  have hjm := commute_step f hsym h1 P3 hik0
  have hjn := commute_step f hsym h1 P4 hik0
  -- hence with `f im`, `f in`, `f il`
  have him := commute_step f hsym h1 P14 hjl
  have hin' := commute_step f hsym h1 P15 hjl
  have hil := commute_step f hsym h1 P16 hjm
  -- hence with `f jk`
  have hjk' := commute_step f hsym h1 P7 him
  rw [hsym j i] at hjl hjm hjn hjk'
  -- with the six duads disjoint from `ij`
  have dkl := (h1 i j k l m n P8).2
  have dkm := (h1 i j k m l n P9).2
  have dkn := (h1 i j k n l m P10).2
  have dlm := (h1 i j l m k n P11).2
  have dln := (h1 i j l n k m P12).2
  have dmn := (h1 i j m n k l P13).2
  have dself : symp (f i j) (f i j) = false := symp_self _
  have hg : ∀ a b : Fin 6, symp (f i j) (f a b) = symp (f i j) (f b a) := fun a b =>
    congrArg _ (hsym a b)
  have all : ∀ a b : Fin 6, a ≠ b → symp (f i j) (f a b) = false := by
    intro a b hab
    rcases cover6 i j k l m n hN a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases cover6 _ _ _ _ _ _ hN b with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | assumption
        | (rwa [hg])
  obtain ⟨a, b, hab, hs⟩ := hnd i j hij
  rw [all a b hab] at hs
  exact Bool.false_ne_true hs

/-- **A nondegenerate doily has contextuality degree at least three.** -/
theorem three_le_doily_of_nondegenerate (f : Fin 6 → Fin 6 → ℕ) (hsym : ∀ i j, f i j = f j i)
    (h1 : ∀ i j k l m n : Fin 6, [i, j, k, l, m, n].Nodup →
      f i j ^^^ f k l = f m n ∧ symp (f i j) (f k l) = false)
    (hnd : ∀ i j : Fin 6, i ≠ j → ∃ k l : Fin 6, k ≠ l ∧ symp (f i j) (f k l) = true)
    (x : ℕ → ZMod 2) : 3 ≤ (sylvesterViolated f x).count true :=
  three_le_sylvester f hsym h1 (sylvester_anticommute f hsym h1 hnd) x

end Contextuality.Pauli
