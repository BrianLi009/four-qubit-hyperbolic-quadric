/-
Released under the MIT license (see LICENSE).
-/
import QuadricDegree.Q8Plus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# All `136` hyperbolic quadrics of the four-qubit space have contextuality degree `315`

`QuadricDegree/Q8Plus.lean` proves `degree 0 = 315` for the real quadric `Q_0`. This file carries
the theorem to every hyperbolic quadric `Q_r` (`Q_0(r) = 0`), with no further data and no further
kernel computation on the contexts.

* `tv r` is the symplectic transvection `t_r(v) = v + B(v, r) r`. It is linear, an involution,
  preserves the symplectic form, and carries `Q_{w+r}` to `Q_w` when `Q_w(r) = 0` (`quadForm_tv`).
* `G r` is the induced map on lines in the normal form `a < b < a + b`. It is a bijection from the
  contexts of `Q_w` to the contexts of `Q_{w+r}` (`contexts_perm`).
* `t_r` is induced by the Clifford unitary `(I + i P(r)) / √2`, which maps `P(v)` to
  `(-1)^{τ(v)} P(t_r v)` with `τ = tauB r`. The sign of the image of a line is the transported
  sign (`negB_tv`). The proof uses only that the phase exponent is a 2-cocycle with values in
  `ℤ/4` (`ph_cocycle`, that is the associativity of the product of three Pauli operators), that it
  is odd exactly on anticommuting pairs (`ph_two`) and its behaviour under a swap (`ph_swap`); each
  is proved one qubit at a time.
* So an assignment `y` of `Q_{w+u}` and the assignment `pull u y` of `Q_w` violate the same number
  of contexts when `u` is singular for `Q_w` (`numViolated_pull`). Two quadrics of the same type
  differ by such a `u`, so they have the same degree (`degree_eq_of_type`); in particular
  `degree r = 315` for every hyperbolic `Q_r` (`degree_hyperbolic`).
-/

set_option linter.unusedSimpArgs false

namespace Contextuality.Pauli

lemma xbit_xor' (u v i : ℕ) : xbit (u ^^^ v) i = (xbit u i ^^ xbit v i) := by
  simp [xbit, Nat.testBit_xor]
lemma zbit_xor' (u v i : ℕ) : zbit (u ^^^ v) i = (zbit u i ^^ zbit v i) := by
  simp [zbit, Nat.testBit_xor]

lemma parity_map_xor {α : Type*} (p q : α → Bool) (l : List α) :
    parity (l.map fun i => p i ^^ q i) = (parity (l.map p) ^^ parity (l.map q)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, parity, List.foldr] at ih ⊢
    rw [ih]
    cases p a <;> cases q a <;> cases List.foldr (· ^^ ·) false (List.map p l) <;>
      cases List.foldr (· ^^ ·) false (List.map q l) <;> rfl

lemma symp_xor_left (a b c : ℕ) : symp (a ^^^ b) c = (symp a c ^^ symp b c) := by
  simp only [symp]
  rw [← parity_map_xor]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [xbit_xor', zbit_xor']
  cases xbit a i <;> cases zbit a i <;> cases xbit b i <;> cases zbit b i <;>
    cases xbit c i <;> cases zbit c i <;> rfl

lemma symp_comm (a b : ℕ) : symp a b = symp b a := by
  simp only [symp]
  congr 1
  apply List.map_congr_left
  intro i _
  cases xbit a i <;> cases zbit a i <;> cases xbit b i <;> cases zbit b i <;> rfl

lemma parity_map_false {α : Type*} (l : List α) : parity (l.map fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [parity] using ih

lemma symp_self (a : ℕ) : symp a a = false := by
  simp only [symp]
  rw [← parity_map_false (List.range 4)]
  congr 1
  apply List.map_congr_left
  intro i _
  cases xbit a i <;> cases zbit a i <;> rfl

lemma symp_xor_right (a b c : ℕ) : symp a (b ^^^ c) = (symp a b ^^ symp a c) := by
  rw [symp_comm, symp_xor_left, symp_comm b, symp_comm c]


lemma symp_zero_left (v : ℕ) : symp 0 v = false := by
  have h : ((List.range 4).map fun i => (xbit 0 i && zbit v i) ^^ (zbit 0 i && xbit v i)) =
      (List.range 4).map fun _ => false :=
    List.map_congr_left (by intro i _; simp [xbit, zbit])
  rw [symp, h, parity_map_false]

/-- `Q_0(u + v) = Q_0(u) + Q_0(v) + B(u, v)`. -/
lemma quadForm_zero_xor (u v : ℕ) :
    quadForm 0 (u ^^^ v) = (quadForm 0 u ^^ quadForm 0 v ^^ symp u v) := by
  simp only [quadForm, symp_zero_left, Bool.xor_false]
  simp only [symp]
  rw [← parity_map_xor, ← parity_map_xor]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [xbit_xor', zbit_xor']
  cases xbit u i <;> cases zbit u i <;> cases xbit v i <;> cases zbit v i <;> rfl

lemma quadForm_eq (w v : ℕ) : quadForm w v = (quadForm 0 v ^^ symp w v) := by
  simp [quadForm, symp_zero_left]

/-- The symplectic transvection `t_r(v) = v + B(v, r) r`. -/
def tv (r v : ℕ) : ℕ := if symp v r then v ^^^ r else v

lemma xor_cancel_right (a b r : ℕ) : (a ^^^ r) ^^^ (b ^^^ r) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases r.testBit i <;> rfl

lemma xor_right_comm' (a b r : ℕ) : (a ^^^ b) ^^^ r = (a ^^^ r) ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases r.testBit i <;> rfl

lemma xor_xor_self_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

lemma xor_xor_self_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

lemma tv_xor (r a b : ℕ) : tv r (a ^^^ b) = tv r a ^^^ tv r b := by
  simp only [tv, symp_xor_left]
  cases ha : symp a r <;> cases hb : symp b r <;> simp
  · exact Nat.xor_assoc a b r
  · exact xor_right_comm' a b r
  · exact (xor_cancel_right a b r).symm

lemma symp_tv (r a : ℕ) : symp (tv r a) r = symp a r := by
  simp only [tv]
  cases ha : symp a r <;> simp [ha, symp_xor_left, symp_self]

lemma tv_tv (r v : ℕ) : tv r (tv r v) = v := by
  have h := symp_tv r v
  cases hv : symp v r
  · simp [tv, hv]
  · rw [hv] at h
    have e : tv r v = v ^^^ r := by simp [tv, hv]
    rw [tv, h, e]
    exact xor_xor_self_right v r

lemma symp_tv_tv (r a b : ℕ) : symp (tv r a) (tv r b) = symp a b := by
  simp only [tv]
  cases ha : symp a r <;> cases hb : symp b r <;>
    simp [symp_xor_left, symp_xor_right, symp_self, ha, hb, symp_comm r b]

lemma tv_lt {r v : ℕ} (hr : r < 256) (hv : v < 256) : tv r v < 256 := by
  simp only [tv]
  split_ifs
  · exact Nat.xor_lt_two_pow (n := 8) hv hr
  · exact hv

lemma tv_pos {r v : ℕ} (hv : 0 < v) : 0 < tv r v := by
  by_contra h
  have h0 : tv r v = 0 := by omega
  have : v = tv r 0 := by rw [← h0, tv_tv]
  have h1 : tv r 0 = 0 := by simp [tv, symp_zero_left]
  omega

/-- If `u` is a singular vector of `Q_w`, the transvection `t_u` carries `Q_{w+u}` to `Q_w`:
`Q_w(t_u v) = Q_w(v) + B(v, u) = Q_{w+u}(v)`. -/
lemma quadForm_tv {w u : ℕ} (hu : quadForm w u = false) (v : ℕ) :
    quadForm w (tv u v) = quadForm (w ^^^ u) v := by
  rw [quadForm_eq w u] at hu
  rw [quadForm_eq w, quadForm_eq (w ^^^ u), symp_xor_left, symp_comm u v]
  simp only [tv]
  cases hv : symp v u
  · simp
  · simp only [ite_true, quadForm_zero_xor, symp_xor_right, hv]
    revert hu
    cases quadForm 0 u <;> cases symp w u <;> cases quadForm 0 v <;> cases symp w v <;> simp

lemma quadForm_tv' {w u : ℕ} (hu : quadForm w u = false) (v : ℕ) :
    quadForm (w ^^^ u) (tv u v) = quadForm w v := by
  rw [← quadForm_tv hu, tv_tv]

/-! ### Lines and their normal form -/

/-- `{p, q, p + q}` is a line of `Q_w`, in any order. -/
def Line (w p q : ℕ) : Prop :=
  IsQuadricPoint w p ∧ IsQuadricPoint w q ∧ IsQuadricPoint w (p ^^^ q) ∧ symp p q = false

lemma Line.symm {w p q : ℕ} (h : Line w p q) : Line w q p :=
  ⟨h.2.1, h.1, by rw [Nat.xor_comm]; exact h.2.2.1, by rw [symp_comm]; exact h.2.2.2⟩

lemma Line.xor_right {w p q : ℕ} (h : Line w p q) : Line w p (p ^^^ q) :=
  ⟨h.1, h.2.2.1, by rw [xor_xor_self_left]; exact h.2.1, by
    rw [symp_xor_right, symp_self, h.2.2.2]; rfl⟩

lemma Line.ne {w p q : ℕ} (h : Line w p q) : p ≠ q := by
  intro e
  have := h.2.2.1.1
  rw [e, Nat.xor_self] at this
  omega

lemma isContext_iff {w a b : ℕ} : IsContext w (a, b) ↔ Line w a b ∧ a < b ∧ b < a ^^^ b := by
  simp only [IsContext, Line]
  tauto

/-- The normal form `(a, b)`, `a < b < a + b`, of the line `{p, q, p + q}`. -/
def norm3 (p q : ℕ) : ℕ × ℕ :=
  if p < q then (if q < p ^^^ q then (p, q) else if p < p ^^^ q then (p, p ^^^ q) else (p ^^^ q, p))
  else (if p < p ^^^ q then (q, p) else if q < p ^^^ q then (q, p ^^^ q) else (p ^^^ q, q))

lemma norm3_eq {p q s : ℕ} (hs : p ^^^ q = s) : norm3 p q =
    if p < q then (if q < s then (p, q) else if p < s then (p, s) else (s, p))
    else (if p < s then (q, p) else if q < s then (q, s) else (s, q)) := by
  subst hs; rfl

lemma xor_ne_left {p q : ℕ} (hq : q ≠ 0) : p ≠ p ^^^ q := by
  intro e
  have h := xor_xor_self_left p q
  rw [← e, Nat.xor_self] at h
  exact hq h.symm

lemma xor_ne_right {p q : ℕ} (hp : p ≠ 0) : q ≠ p ^^^ q := by
  rw [Nat.xor_comm]; exact xor_ne_left hp

lemma norm3_spec {w p q : ℕ} (h : Line w p q) :
    Line w (norm3 p q).1 (norm3 p q).2 ∧ (norm3 p q).1 < (norm3 p q).2 ∧
      (norm3 p q).2 < (norm3 p q).1 ^^^ (norm3 p q).2 := by
  have hpq := h.ne
  have hnps : p ≠ p ^^^ q := xor_ne_left (by have := h.2.1.1; omega)
  have hnqs : q ≠ p ^^^ q := xor_ne_right (by have := h.1.1; omega)
  have L3 := h.xor_right
  have L4 := h.symm.xor_right
  rw [Nat.xor_comm q p] at L4
  have L5 := L3.symm
  have L6 := L4.symm
  have hps : p ^^^ (p ^^^ q) = q := xor_xor_self_left p q
  have hqs : q ^^^ (p ^^^ q) = p := by rw [Nat.xor_comm p q]; exact xor_xor_self_left q p
  have hsp : (p ^^^ q) ^^^ p = q := by rw [Nat.xor_comm]; exact hps
  have hsq : (p ^^^ q) ^^^ q = p := xor_xor_self_right p q
  have hqp : q ^^^ p = p ^^^ q := Nat.xor_comm q p
  unfold norm3
  generalize hs : p ^^^ q = s at *
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨h, h1, by show q < p ^^^ q; rw [hs]; exact h2⟩
  · exact ⟨L3, h3, by show s < p ^^^ s; rw [hps]; omega⟩
  · exact ⟨L5, by show s < p; omega, by show p < s ^^^ p; rw [hsp]; omega⟩
  · exact ⟨h.symm, by show q < p; omega, by show p < q ^^^ p; rw [hqp]; omega⟩
  · exact ⟨L4, h5, by show s < q ^^^ s; rw [hqs]; omega⟩
  · exact ⟨L6, by show s < q; omega, by show q < s ^^^ q; rw [hsq]; omega⟩

lemma norm3_cases (p q : ℕ) :
    norm3 p q = (p, q) ∨ norm3 p q = (p, p ^^^ q) ∨ norm3 p q = (p ^^^ q, p) ∨
      norm3 p q = (q, p) ∨ norm3 p q = (q, p ^^^ q) ∨ norm3 p q = (p ^^^ q, q) := by
  unfold norm3
  split_ifs <;> simp

/-- The normal form does not depend on the order in which the line is given. -/
lemma norm3_perm {a b : ℕ} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) :
    norm3 a (a ^^^ b) = norm3 a b ∧ norm3 (a ^^^ b) a = norm3 a b ∧ norm3 b a = norm3 a b ∧
      norm3 b (a ^^^ b) = norm3 a b ∧ norm3 (a ^^^ b) b = norm3 a b := by
  have hnas : a ≠ a ^^^ b := xor_ne_left hb
  have hnbs : b ≠ a ^^^ b := xor_ne_right ha
  have e1 : a ^^^ (a ^^^ b) = b := xor_xor_self_left a b
  have e2 : (a ^^^ b) ^^^ a = b := by rw [Nat.xor_comm]; exact e1
  have e3 : b ^^^ a = a ^^^ b := Nat.xor_comm b a
  have e4 : b ^^^ (a ^^^ b) = a := by rw [Nat.xor_comm a b]; exact xor_xor_self_left b a
  have e5 : (a ^^^ b) ^^^ b = a := xor_xor_self_right a b
  rw [norm3_eq e1, norm3_eq e2, norm3_eq e3, norm3_eq e4, norm3_eq e5, norm3_eq (rfl : a ^^^ b = a ^^^ b)]
  generalize a ^^^ b = s at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- The map induced by the transvection `t_r` on lines in normal form. -/
def G (r : ℕ) (t : ℕ × ℕ) : ℕ × ℕ := norm3 (tv r t.1) (tv r t.2)

lemma Line.tv {w w' r p q : ℕ} (H : ∀ v, quadForm w' (tv r v) = quadForm w v) (hr : r < 256)
    (h : Line w p q) : Line w' (tv r p) (tv r q) := by
  have pt : ∀ v, IsQuadricPoint w v → IsQuadricPoint w' (Contextuality.Pauli.tv r v) := fun v hv =>
    ⟨tv_pos hv.1, tv_lt hr hv.2.1, by rw [H]; exact hv.2.2⟩
  exact ⟨pt _ h.1, pt _ h.2.1, by rw [← tv_xor]; exact pt _ h.2.2.1, by rw [symp_tv_tv]; exact h.2.2.2⟩

lemma isContext_G {w w' r : ℕ} (H : ∀ v, quadForm w' (tv r v) = quadForm w v) (hr : r < 256)
    {t : ℕ × ℕ} (h : IsContext w t) : IsContext w' (G r t) := by
  obtain ⟨a, b⟩ := t
  exact isContext_iff.2 (norm3_spec (Line.tv H hr (isContext_iff.1 h).1))

lemma G_G {w r : ℕ} {t : ℕ × ℕ} (h : IsContext w t) : G r (G r t) = t := by
  obtain ⟨a, b⟩ := t
  obtain ⟨hl, hab, hbs⟩ := isContext_iff.1 h
  have ha0 : a ≠ 0 := by have := hl.1.1; omega
  have hb0 : b ≠ 0 := by have := hl.2.1.1; omega
  have hne : a ≠ b := by omega
  obtain ⟨p1, p2, p3, p4, p5⟩ := norm3_perm hne ha0 hb0
  have hn : norm3 a b = (a, b) := by
    unfold norm3; simp [hab, hbs]
  have e : Contextuality.Pauli.tv r (Contextuality.Pauli.tv r a ^^^ Contextuality.Pauli.tv r b) = a ^^^ b := by
    rw [← tv_xor, tv_tv]
  simp only [G]
  rcases norm3_cases (Contextuality.Pauli.tv r a) (Contextuality.Pauli.tv r b) with c | c | c | c | c | c <;>
    rw [c] <;> simp only [tv_tv, e] <;> simp only [p1, p2, p3, p4, p5, hn]

/-! ### The contexts of `Q_r` are the images of the contexts of `Q_0` -/

lemma contexts_nodup (w : ℕ) : (contexts w).Nodup := by
  unfold contexts
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ((List.nodup_range).map (fun b b' h => (Prod.mk.inj h).2)).filter _, ?_⟩
  refine (List.nodup_range (n := 256)).imp ?_
  intro a a' hne t h1 h2
  simp only [List.mem_filter, List.mem_map] at h1 h2
  obtain ⟨⟨b, -, rfl⟩, -⟩ := h1
  obtain ⟨⟨b', -, e⟩, -⟩ := h2
  exact hne (Prod.mk.inj e).1.symm

lemma contexts_perm {w u : ℕ} (hu : u < 256) (h : quadForm w u = false) :
    ((contexts w).map (G u)).Perm (contexts (w ^^^ u)) := by
  apply (List.perm_ext_iff_of_nodup ?_ (contexts_nodup _)).2
  · intro t
    simp only [List.mem_map, mem_contexts]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact isContext_G (quadForm_tv' h) hu hs
    · intro ht
      exact ⟨G u t, isContext_G (quadForm_tv h) hu ht, G_G ht⟩
  · exact (contexts_nodup w).map_on fun s hs s' hs' e => by
      rw [← G_G (mem_contexts.1 hs), e, G_G (mem_contexts.1 hs')]

/-! ### The phase as a 2-cocycle with values in `ℤ/4` -/

/-- The phase exponent in `ℤ/4`. -/
def ph (u v : ℕ) : ZMod 4 := (phase u v : ℕ)

/-- The phase exponent of qubit `i` in `ℤ/4`. -/
def p1 (u v i : ℕ) : ZMod 4 := (phase1 (xbit u i) (zbit u i) (xbit v i) (zbit v i) : ℕ)

/-- The term of qubit `i` in the symplectic form. -/
def t1 (u v i : ℕ) : Bool := (xbit u i && zbit v i) ^^ (zbit u i && xbit v i)

/-- A bit in `ℤ/4`. -/
def z4 (b : Bool) : ZMod 4 := if b then 1 else 0

lemma ph_eq (u v : ℕ) : ph u v = p1 u v 0 + p1 u v 1 + p1 u v 2 + p1 u v 3 := by
  simp only [ph, phase, p1, ZMod.natCast_mod, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

lemma symp_eq (u v : ℕ) : symp u v = (t1 u v 0 ^^ t1 u v 1 ^^ t1 u v 2 ^^ t1 u v 3) := by
  simp only [symp, t1, parity, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.foldr]
  generalize ((xbit u 0 && zbit v 0) ^^ (zbit u 0 && xbit v 0)) = a
  generalize ((xbit u 1 && zbit v 1) ^^ (zbit u 1 && xbit v 1)) = b
  generalize ((xbit u 2 && zbit v 2) ^^ (zbit u 2 && xbit v 2)) = c
  generalize ((xbit u 3 && zbit v 3) ^^ (zbit u 3 && xbit v 3)) = d
  revert a b c d; decide

lemma p1_swap (u v i : ℕ) : p1 u v i = p1 v u i + 2 * z4 (t1 u v i) := by
  simp only [p1, t1]
  cases xbit u i <;> cases zbit u i <;> cases xbit v i <;> cases zbit v i <;> decide

lemma p1_two (u v i : ℕ) : 2 * p1 u v i = 2 * z4 (t1 u v i) := by
  simp only [p1, t1]
  cases xbit u i <;> cases zbit u i <;> cases xbit v i <;> cases zbit v i <;> decide

lemma p1_cocycle (u v w i : ℕ) : p1 u v i + p1 (u ^^^ v) w i = p1 v w i + p1 u (v ^^^ w) i := by
  simp only [p1, xbit_xor', zbit_xor']
  cases xbit u i <;> cases zbit u i <;> cases xbit v i <;> cases zbit v i <;>
    cases xbit w i <;> cases zbit w i <;> decide

lemma p1_self (u i : ℕ) : p1 u u i = 0 := by
  simp only [p1]
  cases xbit u i <;> cases zbit u i <;> decide

lemma p1_zero_left (v i : ℕ) : p1 0 v i = 0 := by
  have hx : xbit 0 i = false := by simp [xbit]
  have hz : zbit 0 i = false := by simp [zbit]
  simp only [p1, hx, hz]
  cases xbit v i <;> cases zbit v i <;> decide

lemma z4_sum : ∀ a b c d : Bool,
    2 * z4 a + 2 * z4 b + 2 * z4 c + 2 * z4 d = 2 * z4 (a ^^ b ^^ c ^^ d) := by decide

/-- `P(u) P(v) = (-1)^{B(u,v)} P(v) P(u)`. -/
lemma ph_swap (u v : ℕ) : ph u v = ph v u + 2 * z4 (symp u v) := by
  rw [ph_eq, ph_eq, symp_eq, ← z4_sum, p1_swap u v 0, p1_swap u v 1, p1_swap u v 2, p1_swap u v 3]
  ring

/-- The phase is odd exactly when the operators anticommute. -/
lemma ph_two (u v : ℕ) : 2 * ph u v = 2 * z4 (symp u v) := by
  rw [ph_eq, symp_eq, ← z4_sum, ← p1_two u v 0, ← p1_two u v 1, ← p1_two u v 2, ← p1_two u v 3]
  ring

/-- Associativity of the product of three Pauli operators. -/
lemma ph_cocycle (u v w : ℕ) : ph u v + ph (u ^^^ v) w = ph v w + ph u (v ^^^ w) := by
  simp only [ph_eq]
  linear_combination p1_cocycle u v w 0 + p1_cocycle u v w 1 + p1_cocycle u v w 2 + p1_cocycle u v w 3

lemma ph_self (u : ℕ) : ph u u = 0 := by simp [ph_eq, p1_self]

lemma ph_zero_left (v : ℕ) : ph 0 v = 0 := by simp [ph_eq, p1_zero_left]

lemma negB_iff (u v : ℕ) : negB u v = decide (ph u v = 2) := by
  have h : phase u v < 4 := Nat.mod_lt _ (by norm_num)
  have key : ∀ n : ℕ, n < 4 → (n == 2) = decide ((n : ZMod 4) = 2) := by
    intro n hn; interval_cases n <;> decide
  exact key _ h

/-! ### Signs -/

/-- The sign correction of the Clifford unitary `(I + i P(r)) / √2`, which induces `t_r`:
`U P(v) U† = (-1) ^ tauB r v • P(t_r v)`. -/
def tauB (r v : ℕ) : Bool := symp v r && (phase r v == 1)

lemma tauB_iff (r v : ℕ) : tauB r v = (symp v r && decide (ph r v = 1)) := by
  have h : phase r v < 4 := Nat.mod_lt _ (by norm_num)
  have key : ∀ n : ℕ, n < 4 → (n == 1) = decide ((n : ZMod 4) = 1) := by
    intro n hn; interval_cases n <;> decide
  unfold tauB ph
  rw [key _ h]

/-- On commuting operators the sign does not depend on the order. -/
lemma negB_comm {p q : ℕ} (h : symp p q = false) : negB q p = negB p q := by
  have := ph_swap p q
  rw [h] at this
  simp only [negB_iff, this, z4, Bool.false_eq_true, ite_false, mul_zero, add_zero]

lemma negB_xor_right {p q : ℕ} (h : symp p q = false) : negB p (p ^^^ q) = negB p q := by
  have c := ph_cocycle p p q
  have t := ph_two p q
  rw [h] at t
  rw [ph_self, Nat.xor_self, ph_zero_left] at c
  simp only [negB_iff]
  generalize ph p q = A at *
  generalize ph p (p ^^^ q) = X at *
  simp only [z4, Bool.false_eq_true, ite_false, mul_zero] at t
  revert A X; decide

/-- The sign of a line in normal form is the sign of the line in the order it was given. -/
lemma negB_norm3 {p q : ℕ} (h : symp p q = false) :
    negB (norm3 p q).1 (norm3 p q).2 = negB p q := by
  have hps : symp p (p ^^^ q) = false := by rw [symp_xor_right, symp_self, h]; rfl
  have hqp : symp q p = false := by rw [symp_comm]; exact h
  have hqs : symp q (q ^^^ p) = false := by rw [symp_xor_right, symp_self, hqp]; rfl
  have e : q ^^^ p = p ^^^ q := Nat.xor_comm q p
  rcases norm3_cases p q with c | c | c | c | c | c <;> rw [c]
  · exact negB_xor_right h
  · show negB (p ^^^ q) p = negB p q
    rw [negB_comm hps, negB_xor_right h]
  · exact negB_comm h
  · show negB q (p ^^^ q) = negB p q
    rw [← e, negB_xor_right hqp, negB_comm h]
  · show negB (p ^^^ q) q = negB p q
    rw [← e, negB_comm hqs, negB_xor_right hqp, negB_comm h]

lemma xor_xor_cancel_mid (r b : ℕ) : r ^^^ (b ^^^ r) = b := by
  rw [Nat.xor_comm b r]; exact xor_xor_self_left r b

/-- Transport of signs: `s(t_r a, t_r b) = s(a, b) + τ(a) + τ(b) + τ(a + b)` for commuting `a, b`. -/
lemma negB_tv (r : ℕ) {a b : ℕ} (h : symp a b = false) :
    negB (tv r a) (tv r b) = (negB a b ^^ tauB r a ^^ tauB r b ^^ tauB r (a ^^^ b)) := by
  have tA := ph_two a b
  rw [h] at tA
  simp only [z4, Bool.false_eq_true, ite_false, mul_zero] at tA
  simp only [negB_iff, tauB_iff, tv, symp_xor_left]
  cases ha : symp a r <;> cases hb : symp b r
  · simp
  · -- only `b` moves
    have c := ph_cocycle a b r
    have s1 := ph_swap (a ^^^ b) r
    have s2 := ph_swap b r
    have o1 := ph_two r b
    have o2 := ph_two r (a ^^^ b)
    rw [symp_xor_left, ha, hb] at s1
    rw [hb] at s2
    rw [symp_comm, hb] at o1
    rw [symp_comm, symp_xor_left, ha, hb] at o2
    rw [s1, s2] at c
    clear s1 s2
    simp [z4] at c o1 o2
    simp only [Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor, ite_true, ite_false,
      Bool.false_eq_true]
    generalize ph a b = A at *
    generalize ph a (b ^^^ r) = X at *
    generalize ph r b = Rb at *
    generalize ph r (a ^^^ b) = Rab at *
    revert A X Rb Rab; decide
  · -- only `a` moves
    have c := ph_cocycle r a b
    have o1 := ph_two r a
    have o2 := ph_two r (a ^^^ b)
    rw [symp_comm, ha] at o1
    rw [symp_comm, symp_xor_left, ha, hb] at o2
    rw [Nat.xor_comm r a] at c
    simp [z4] at o1 o2
    simp only [Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor, ite_true, ite_false,
      Bool.false_eq_true]
    generalize ph a b = A at *
    generalize ph (a ^^^ r) b = X at *
    generalize ph r a = Ra at *
    generalize ph r (a ^^^ b) = Rab at *
    revert A X Ra Rab; decide
  · -- both move
    have c := ph_cocycle a r (b ^^^ r)
    have c2 := ph_cocycle r r b
    have s1 := ph_swap a r
    have o1 := ph_two r a
    have o2 := ph_two r b
    rw [ha] at s1
    rw [symp_comm, ha] at o1
    rw [symp_comm, hb] at o2
    rw [xor_xor_cancel_mid, s1] at c
    rw [ph_self, Nat.xor_self, ph_zero_left, Nat.xor_comm r b] at c2
    clear s1
    simp [z4] at c c2 o1 o2
    simp only [Bool.false_and, Bool.true_and, Bool.xor_false, Bool.false_xor, ite_true, ite_false,
      Bool.false_eq_true, Bool.xor_self]
    generalize ph a b = A at *
    generalize ph (a ^^^ r) (b ^^^ r) = X at *
    generalize ph r a = Ra at *
    generalize ph r b = Rb at *
    generalize ph r (b ^^^ r) = Y at *
    revert A X Ra Rb Y; decide

/-! ### Transport of assignments -/

/-- The sign correction as an element of `ZMod 2`. -/
def tau (r v : ℕ) : ZMod 2 := b2 (tauB r v)

/-- The assignment of `Q_0` that corresponds to the assignment `y` of `Q_r`. -/
def pull (r : ℕ) (y : ℕ → ZMod 2) : ℕ → ZMod 2 := fun u => y (tv r u) + tau r u

lemma sum_norm3 (y : ℕ → ZMod 2) (p q : ℕ) :
    y (norm3 p q).1 + y (norm3 p q).2 + y ((norm3 p q).1 ^^^ (norm3 p q).2) =
      y p + y q + y (p ^^^ q) := by
  have e1 : p ^^^ (p ^^^ q) = q := xor_xor_self_left p q
  have e2 : (p ^^^ q) ^^^ p = q := by rw [Nat.xor_comm]; exact e1
  have e3 : q ^^^ p = p ^^^ q := Nat.xor_comm q p
  have e4 : q ^^^ (p ^^^ q) = p := by rw [Nat.xor_comm p q]; exact xor_xor_self_left q p
  have e5 : (p ^^^ q) ^^^ q = p := xor_xor_self_right p q
  rcases norm3_cases p q with c | c | c | c | c | c <;> rw [c] <;>
    simp only [e1, e2, e3, e4, e5] <;> ring

/-- `y` violates the image of a context exactly when `pull r y` violates the context. -/
lemma violated_G (r : ℕ) (y : ℕ → ZMod 2) {w : ℕ} {t : ℕ × ℕ} (ht : IsContext w t) :
    Violated y (G r t) ↔ Violated (pull r y) t := by
  obtain ⟨a, b⟩ := t
  have hab : symp a b = false := ht.2.2.2.2.2
  have hs : symp (tv r a) (tv r b) = false := by rw [symp_tv_tv]; exact hab
  simp only [Violated, G, pull, tau, negBit]
  rw [sum_norm3, negB_norm3 hs, negB_tv r hab, b2_xor, b2_xor, b2_xor, ← tv_xor]
  generalize y (tv r a) = Y1
  generalize y (tv r b) = Y2
  generalize y (tv r (a ^^^ b)) = Y3
  generalize b2 (negB a b) = N
  generalize b2 (tauB r a) = T1
  generalize b2 (tauB r b) = T2
  generalize b2 (tauB r (a ^^^ b)) = T3
  revert Y1 Y2 Y3 N T1 T2 T3; decide

/-- If `u` is a singular vector of `Q_w`, an assignment of `Q_{w+u}` and its pull-back to `Q_w`
violate equally many contexts. -/
theorem numViolated_pull {w u : ℕ} (hu : u < 256) (h : quadForm w u = false) (y : ℕ → ZMod 2) :
    numViolated (w ^^^ u) y = numViolated w (pull u y) := by
  unfold numViolated
  rw [← ((contexts_perm hu h).filter _).length_eq, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro t ht
  simp only [Function.comp, decide_eq_decide]
  exact violated_G u y (mem_contexts.1 ht)

/-- Every assignment of `Q_w` is a pull-back. -/
lemma pull_surjective (u : ℕ) (x : ℕ → ZMod 2) :
    pull u (fun v => x (tv u v) + tau u (tv u v)) = x := by
  funext v
  simp only [pull, tv_tv]
  generalize x v = X
  generalize tau u v = T
  revert X T; decide

lemma range_numViolated_xor {w u : ℕ} (hu : u < 256) (h : quadForm w u = false) :
    Set.range (numViolated (w ^^^ u)) = Set.range (numViolated w) := by
  apply Set.eq_of_subset_of_subset
  · rintro n ⟨y, rfl⟩
    exact ⟨pull u y, (numViolated_pull hu h y).symm⟩
  · rintro n ⟨x, rfl⟩
    exact ⟨fun v => x (tv u v) + tau u (tv u v), by rw [numViolated_pull hu h, pull_surjective]⟩

theorem degree_xor {w u : ℕ} (hu : u < 256) (h : quadForm w u = false) :
    degree (w ^^^ u) = degree w := by
  rw [degree, degree, range_numViolated_xor hu h]

/-- **Two quadrics of the same type have the same contextuality degree.** The quadrics of the
four-qubit space are the `Q_w`, `w ∈ 𝔽₂⁸`; `Q_w` is hyperbolic when `Q_0(w) = 0` and elliptic when
`Q_0(w) = 1`. -/
theorem degree_eq_of_type {w w' : ℕ} (hw : w < 256) (hw' : w' < 256)
    (h : quadForm 0 w = quadForm 0 w') : degree w' = degree w := by
  have hu : w ^^^ w' < 256 := Nat.xor_lt_two_pow (n := 8) hw hw'
  have hq : quadForm w (w ^^^ w') = false := by
    rw [quadForm_eq, quadForm_zero_xor, symp_xor_right, symp_self, h]
    cases quadForm 0 w' <;> cases symp w w' <;> rfl
  have e := degree_xor hu hq
  rwa [xor_xor_self_left] at e

/-- **Every hyperbolic quadric of the four-qubit space has contextuality degree `315`.** -/
theorem degree_hyperbolic {r : ℕ} (hr : r < 256) (h0 : quadForm 0 r = false) : degree r = 315 := by
  rw [degree_eq_of_type (w := 0) (by norm_num) hr (by rw [h0]; decide)]
  exact Q8Plus.degree_eq_315

/-- There are `136` hyperbolic and `120` elliptic quadrics. -/
theorem card_hyperbolic : ((List.range 256).filter fun r => !quadForm 0 r).length = 136 := by
  decide +kernel

theorem card_elliptic : ((List.range 256).filter fun r => quadForm 0 r).length = 120 := by
  decide +kernel

end Contextuality.Pauli
