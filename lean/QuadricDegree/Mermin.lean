/-
Released under the MIT license (see LICENSE).
-/
import QuadricDegree.Transport

/-!
# The Peres–Mermin parity lemma

Nine four-qubit Pauli observables form a *grid* if they can be written in a `3 × 3` array whose
rows and columns are contexts. Such a grid is determined by four of its points,

```
  a        b        a + b
  c        d        c + d
  a + c    b + d    a + b + c + d
```

and its rows and columns are contexts exactly when `a, b`, `c, d`, `a, c` and `b, d` commute and
`B(a, d) = B(b, c)`. `mermin` proves: if moreover `a, d` anticommute (so that two points anticommute
whenever they are in different rows and different columns), then the signs of the six contexts
have odd sum. This is the lemma "Peres–Mermin parity" of the paper, for four qubits.

The proof writes the phase exponent as `φ(u, v) = γ(u) + γ(v) - γ(u + v) + 2 β(u, v)` in `ℤ/4`,
where `γ` counts the factors `Y` and `β(u, v) = Σᵢ zᵢ(u) xᵢ(v)` (`ph_decomp`); this is
`Y = i X Z` and `Z X = - X Z`. Summing over the six contexts, the terms `γ` cancel up to twice
the quadratic form, and the terms `β` leave `B(b, c) = 1`.
-/

set_option linter.unusedSimpArgs false

namespace Contextuality.Pauli

/-- The term of qubit `i` in `γ`: `1` if the factor is `Y`. -/
def g1 (v i : ℕ) : ZMod 4 := z4 (xbit v i && zbit v i)

/-- The term of qubit `i` in `β`. -/
def b1 (u v i : ℕ) : Bool := zbit u i && xbit v i

/-- The number of factors `Y`, in `ℤ/4`. -/
def gam (v : ℕ) : ZMod 4 := g1 v 0 + g1 v 1 + g1 v 2 + g1 v 3

/-- The bilinear form `β(u, v) = Σᵢ zᵢ(u) xᵢ(v)`. -/
def bet (u v : ℕ) : Bool := b1 u v 0 ^^ b1 u v 1 ^^ b1 u v 2 ^^ b1 u v 3

/-- The parity of the number of factors `Y`. -/
def qy (v : ℕ) : Bool :=
  (xbit v 0 && zbit v 0) ^^ (xbit v 1 && zbit v 1) ^^ (xbit v 2 && zbit v 2) ^^ (xbit v 3 && zbit v 3)

lemma p1_decomp (u v i : ℕ) :
    p1 u v i + g1 (u ^^^ v) i = g1 u i + g1 v i + 2 * z4 (b1 u v i) := by
  simp only [p1, g1, b1, xbit_xor', zbit_xor']
  cases xbit u i <;> cases zbit u i <;> cases xbit v i <;> cases zbit v i <;> decide

/-- `φ(u, v) + γ(u + v) = γ(u) + γ(v) + 2 β(u, v)`. -/
lemma ph_decomp (u v : ℕ) : ph u v + gam (u ^^^ v) = gam u + gam v + 2 * z4 (bet u v) := by
  rw [ph_eq, bet, ← z4_sum]
  simp only [gam]
  linear_combination p1_decomp u v 0 + p1_decomp u v 1 + p1_decomp u v 2 + p1_decomp u v 3

lemma gam_two (v : ℕ) : 2 * gam v = 2 * z4 (qy v) := by
  rw [qy, ← z4_sum]
  simp only [gam, g1]
  ring

lemma b1_xor_left (a b c i : ℕ) : b1 (a ^^^ b) c i = (b1 a c i ^^ b1 b c i) := by
  simp only [b1, zbit_xor']
  cases zbit a i <;> cases zbit b i <;> cases xbit c i <;> rfl

lemma b1_xor_right (a b c i : ℕ) : b1 a (b ^^^ c) i = (b1 a b i ^^ b1 a c i) := by
  simp only [b1, xbit_xor']
  cases zbit a i <;> cases xbit b i <;> cases xbit c i <;> rfl

lemma bet_xor_left (a b c : ℕ) : bet (a ^^^ b) c = (bet a c ^^ bet b c) := by
  simp only [bet, b1_xor_left]
  generalize b1 a c 0 = p0; generalize b1 a c 1 = p1; generalize b1 a c 2 = p2
  generalize b1 a c 3 = p3; generalize b1 b c 0 = q0; generalize b1 b c 1 = q1
  generalize b1 b c 2 = q2; generalize b1 b c 3 = q3
  revert p0 p1 p2 p3 q0 q1 q2 q3; decide

lemma bet_xor_right (a b c : ℕ) : bet a (b ^^^ c) = (bet a b ^^ bet a c) := by
  simp only [bet, b1_xor_right]
  generalize b1 a b 0 = p0; generalize b1 a b 1 = p1; generalize b1 a b 2 = p2
  generalize b1 a b 3 = p3; generalize b1 a c 0 = q0; generalize b1 a c 1 = q1
  generalize b1 a c 2 = q2; generalize b1 a c 3 = q3
  revert p0 p1 p2 p3 q0 q1 q2 q3; decide

/-- `β(u, v) + β(v, u) = B(u, v)`. -/
lemma bet_swap (u v : ℕ) : (bet u v ^^ bet v u) = symp u v := by
  rw [symp_eq]
  simp only [bet, b1, t1]
  generalize xbit u 0 = a0; generalize xbit u 1 = a1; generalize xbit u 2 = a2
  generalize xbit u 3 = a3; generalize zbit u 0 = a4; generalize zbit u 1 = a5
  generalize zbit u 2 = a6; generalize zbit u 3 = a7
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;>
    cases a7 <;> simp <;>
    (generalize xbit v 0 = c0; generalize xbit v 1 = c1; generalize xbit v 2 = c2
     generalize xbit v 3 = c3; generalize zbit v 0 = c4; generalize zbit v 1 = c5
     generalize zbit v 2 = c6; generalize zbit v 3 = c7
     revert c0 c1 c2 c3 c4 c5 c6 c7; decide)

lemma qy_eq (v : ℕ) : qy v = quadForm 0 v := by
  simp only [quadForm, symp_zero_left, Bool.xor_false, qy, parity, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.foldr]
  generalize (xbit v 0 && zbit v 0) = a; generalize (xbit v 1 && zbit v 1) = b
  generalize (xbit v 2 && zbit v 2) = c; generalize (xbit v 3 && zbit v 3) = d
  revert a b c d; decide

lemma qy_xor (u v : ℕ) : qy (u ^^^ v) = (qy u ^^ qy v ^^ symp u v) := by
  rw [qy_eq, qy_eq, qy_eq, quadForm_zero_xor]

lemma xor_grid (a b c d : ℕ) : (a ^^^ c) ^^^ (b ^^^ d) = (a ^^^ b) ^^^ (c ^^^ d) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

/-- The six phases of a grid add up to `2` in `ℤ/4`. -/
lemma mermin_sum {a b c d : ℕ} (hab : symp a b = false) (hcd : symp c d = false)
    (hac : symp a c = false) (hbd : symp b d = false) (had : symp a d = true)
    (hbc : symp b c = true) :
    ph a b + ph c d + ph (a ^^^ c) (b ^^^ d) + ph a c + ph b d + ph (a ^^^ b) (c ^^^ d) = 2 := by
  have E1 := ph_decomp a b
  have E2 := ph_decomp c d
  have E3 := ph_decomp (a ^^^ c) (b ^^^ d)
  have E4 := ph_decomp a c
  have E5 := ph_decomp b d
  have E6 := ph_decomp (a ^^^ b) (c ^^^ d)
  rw [xor_grid] at E3
  have hG : ph a b + ph c d + ph (a ^^^ c) (b ^^^ d) + ph a c + ph b d + ph (a ^^^ b) (c ^^^ d) +
      2 * gam ((a ^^^ b) ^^^ (c ^^^ d)) =
      2 * gam a + 2 * gam b + 2 * gam c + 2 * gam d + 2 * z4 (bet a b) + 2 * z4 (bet c d) +
        2 * z4 (bet (a ^^^ c) (b ^^^ d)) + 2 * z4 (bet a c) + 2 * z4 (bet b d) +
        2 * z4 (bet (a ^^^ b) (c ^^^ d)) := by
    linear_combination E1 + E2 + E3 + E4 + E5 + E6
  have hq : qy ((a ^^^ b) ^^^ (c ^^^ d)) = (qy a ^^ qy b ^^ qy c ^^ qy d) := by
    rw [qy_xor, qy_xor a b, qy_xor c d, symp_xor_left, symp_xor_right, symp_xor_right, hab, hcd,
      hac, had, hbc, hbd]
    cases qy a <;> cases qy b <;> cases qy c <;> cases qy d <;> rfl
  have hcb : bet c b = !bet b c := by
    have h := bet_swap b c
    rw [hbc] at h
    revert h
    cases bet b c <;> cases bet c b <;> simp
  rw [gam_two, gam_two a, gam_two b, gam_two c, gam_two d, hq, bet_xor_left, bet_xor_left,
    bet_xor_right, bet_xor_right, bet_xor_right, bet_xor_right, hcb] at hG
  generalize ph a b + ph c d + ph (a ^^^ c) (b ^^^ d) + ph a c + ph b d + ph (a ^^^ b) (c ^^^ d) = G
    at hG ⊢
  generalize qy a = qa at hG; generalize qy b = qb at hG; generalize qy c = qc at hG
  generalize qy d = qd at hG; generalize bet a b = x1 at hG; generalize bet c d = x2 at hG
  generalize bet a c = x3 at hG; generalize bet b d = x4 at hG; generalize bet a d = x5 at hG
  generalize bet b c = x6 at hG
  revert G qa qb qc qd x1 x2 x3 x4 x5 x6
  decide

/-- **Peres–Mermin parity.** In a grid of nine Pauli observables whose rows and columns are
contexts, and in which two observables anticommute whenever they are in different rows and
different columns, the signs of the six contexts have odd sum. -/
theorem mermin {a b c d : ℕ} (hab : symp a b = false) (hcd : symp c d = false)
    (hac : symp a c = false) (hbd : symp b d = false) (had : symp a d = true)
    (hbc : symp b c = true) :
    (negB a b ^^ negB c d ^^ negB (a ^^^ c) (b ^^^ d) ^^ negB a c ^^ negB b d ^^
      negB (a ^^^ b) (c ^^^ d)) = true := by
  have hs := mermin_sum hab hcd hac hbd had hbc
  have h3 : symp (a ^^^ c) (b ^^^ d) = false := by
    rw [symp_xor_left, symp_xor_right, symp_xor_right, hab, had, symp_comm c b, hbc, hcd]; rfl
  have h6 : symp (a ^^^ b) (c ^^^ d) = false := by
    rw [symp_xor_left, symp_xor_right, symp_xor_right, hac, had, hbc, hbd]; rfl
  have t1 := ph_two a b
  have t2 := ph_two c d
  have t3 := ph_two (a ^^^ c) (b ^^^ d)
  have t4 := ph_two a c
  have t5 := ph_two b d
  have t6 := ph_two (a ^^^ b) (c ^^^ d)
  rw [hab] at t1; rw [hcd] at t2; rw [h3] at t3; rw [hac] at t4; rw [hbd] at t5; rw [h6] at t6
  simp only [z4, Bool.false_eq_true, ite_false, mul_zero] at t1 t2 t3 t4 t5 t6
  simp only [negB_iff]
  generalize ph a b = p1 at *
  generalize ph c d = p2 at *
  generalize ph (a ^^^ c) (b ^^^ d) = p3 at *
  generalize ph a c = p4 at *
  generalize ph b d = p5 at *
  generalize ph (a ^^^ b) (c ^^^ d) = p6 at *
  clear hab hcd hac hbd had hbc h3 h6
  revert p1 p2 p3 p4 p5 p6
  decide

/-- The remaining anticommutation relations of the grid follow from `B(a, d) = B(b, c) = 1`: two
points in different rows and different columns anticommute. -/
theorem grid_anticommute {a b c d : ℕ} (hab : symp a b = false) (hcd : symp c d = false)
    (hac : symp a c = false) (hbd : symp b d = false) (had : symp a d = true)
    (hbc : symp b c = true) :
    symp a (c ^^^ d) = true ∧ symp a (b ^^^ d) = true ∧
      symp a ((a ^^^ b) ^^^ (c ^^^ d)) = true ∧ symp b (c ^^^ d) = true ∧
      symp b (a ^^^ c) = true ∧ symp b ((a ^^^ b) ^^^ (c ^^^ d)) = true ∧
      symp (a ^^^ b) c = true ∧ symp (a ^^^ b) d = true ∧
      symp (a ^^^ b) (a ^^^ c) = true ∧ symp (a ^^^ b) (b ^^^ d) = true ∧
      symp c (b ^^^ d) = true ∧ symp c ((a ^^^ b) ^^^ (c ^^^ d)) = true ∧
      symp d (a ^^^ c) = true ∧ symp d ((a ^^^ b) ^^^ (c ^^^ d)) = true ∧
      symp (c ^^^ d) (a ^^^ c) = true ∧ symp (c ^^^ d) (b ^^^ d) = true := by
  have hba := symp_comm b a ▸ hab
  have hdc := symp_comm d c ▸ hcd
  have hca := symp_comm c a ▸ hac
  have hdb := symp_comm d b ▸ hbd
  have hda := symp_comm d a ▸ had
  have hcb := symp_comm c b ▸ hbc
  simp [symp_xor_left, symp_xor_right, symp_self, hab, hcd, hac, hbd, had, hbc, hba, hdc, hca,
    hdb, hda, hcb]

end Contextuality.Pauli
