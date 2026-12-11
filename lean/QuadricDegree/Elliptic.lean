/-
Released under the MIT license (see LICENSE).
-/
import QuadricDegree.Transport
import QuadricDegree.EllipticData
import QuadricDegree.WholeSpaceData

/-!
# The elliptic quadrics and the whole space

The paper proves `deg Q⁻(7,2) = 315` and `deg W(7,2) = 1575`. The lower bound for the elliptic
quadric rests on a certified computation that is not formalised. This file proves everything else:

* `Elliptic.witness_check`, `degree_elliptic_le`: every elliptic quadric has degree at most `315`.
* `WholeSpace.witness_check`, `degreeW_le`: the whole space has degree at most `1575`.
* `sum_elliptic`: every context of `W(7,2)` lies in exactly `24` of the `120` elliptic quadrics, so
  the numbers of violated contexts of the elliptic quadrics add up to `24` times the number of
  violated contexts of `W(7,2)`.
* `degree_elliptic_eq`, `degreeW_eq`: **if** one elliptic quadric has degree at least `315`
  (`EllipticLowerBound`), then every elliptic quadric has degree exactly `315` and the whole space
  has degree exactly `1575`.

So the hypothesis `EllipticLowerBound : 315 ≤ degree 17` is the only part of the theorem that is
not checked by the kernel.
-/

namespace Contextuality.Pauli

/-! ### Upper bounds -/

/-- An assignment of the elliptic quadric `Q_17` that violates exactly `315` contexts. -/
theorem Elliptic.witness_check :
    numViolated 17 (fun p => b2 (Elliptic.witness.testBit p)) = 315 := by
  unfold numViolated
  rw [Elliptic.contexts_eq]
  decide +kernel

/-- An assignment of `W(7,2)` that violates exactly `1575` contexts. -/
theorem WholeSpace.witness_check :
    numViolatedW (fun p => b2 (WholeSpace.witness.testBit p)) = 1575 := by
  unfold numViolatedW
  rw [WholeSpace.contexts_eq]
  decide +kernel

lemma degree_le_numViolated (w : ℕ) (x : ℕ → ZMod 2) : degree w ≤ numViolated w x :=
  Nat.sInf_le ⟨x, rfl⟩

lemma degreeW_le_numViolatedW (x : ℕ → ZMod 2) : degreeW ≤ numViolatedW x :=
  Nat.sInf_le ⟨x, rfl⟩

/-- **Every elliptic quadric of the four-qubit space has contextuality degree at most `315`.** -/
theorem degree_elliptic_le {w : ℕ} (hw : w < 256) (h : quadForm 0 w = true) : degree w ≤ 315 := by
  rw [degree_eq_of_type (w := 17) (by norm_num) hw (by rw [h]; decide), ← Elliptic.witness_check]
  exact degree_le_numViolated _ _

/-- **The four-qubit space `W(7,2)` has contextuality degree at most `1575`.** -/
theorem degreeW_le : degreeW ≤ 1575 := by
  rw [← WholeSpace.witness_check]
  exact degreeW_le_numViolatedW _

/-! ### A fast quadratic form for the kernel -/

/-- `Q_w(v)` computed with bit operations: the parity of the four-bit number
`x_v z_v + x_w z_v + z_w x_v` (componentwise products), read from the table `0x6996`. -/
def qfast (w v : ℕ) : Bool :=
  (0x6996 >>> (((v &&& 15) &&& (v >>> 4)) ^^^ ((w &&& 15) &&& (v >>> 4)) ^^^
    ((w >>> 4) &&& (v &&& 15)))) % 2 == 1

def qfastOK (c : ℕ) : Bool :=
  (List.range' (64 * c) 64).all fun w => (List.range 256).all fun v => quadForm w v == qfast w v

theorem qfastOK_0 : qfastOK 0 = true := by decide +kernel
theorem qfastOK_1 : qfastOK 1 = true := by decide +kernel
theorem qfastOK_2 : qfastOK 2 = true := by decide +kernel
theorem qfastOK_3 : qfastOK 3 = true := by decide +kernel

theorem qfastOK_all : ∀ c ∈ List.range 4, qfastOK c = true := by
  rw [show List.range 4 = [
    0, 1, 2, 3]
    by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨
    qfastOK_0, qfastOK_1, qfastOK_2, qfastOK_3⟩

lemma qfast_eq {w v : ℕ} (hw : w < 256) (hv : v < 256) : quadForm w v = qfast w v := by
  have h := qfastOK_all (w / 64) (List.mem_range.2 (by omega))
  simp only [qfastOK, List.all_eq_true, List.mem_range'_1, List.mem_range, beq_iff_eq] at h
  exact h w ⟨by omega, by omega⟩ v hv

/-! ### Every context of `W(7,2)` lies in `24` elliptic quadrics -/

/-- The number of elliptic quadrics through both points of each context of the chunk is `24`. -/
def cntOK (c : ℕ) : Bool := (WholeSpace.cchunk c).all fun t =>
  ((List.range 256).filter fun w => qfast 0 w && !qfast w t.1 && !qfast w t.2).length == 24

theorem cntOK_0 : cntOK 0 = true := by decide +kernel
theorem cntOK_1 : cntOK 1 = true := by decide +kernel
theorem cntOK_2 : cntOK 2 = true := by decide +kernel
theorem cntOK_3 : cntOK 3 = true := by decide +kernel
theorem cntOK_4 : cntOK 4 = true := by decide +kernel
theorem cntOK_5 : cntOK 5 = true := by decide +kernel
theorem cntOK_6 : cntOK 6 = true := by decide +kernel
theorem cntOK_7 : cntOK 7 = true := by decide +kernel
theorem cntOK_8 : cntOK 8 = true := by decide +kernel
theorem cntOK_9 : cntOK 9 = true := by decide +kernel
theorem cntOK_10 : cntOK 10 = true := by decide +kernel
theorem cntOK_11 : cntOK 11 = true := by decide +kernel
theorem cntOK_12 : cntOK 12 = true := by decide +kernel
theorem cntOK_13 : cntOK 13 = true := by decide +kernel
theorem cntOK_14 : cntOK 14 = true := by decide +kernel
theorem cntOK_15 : cntOK 15 = true := by decide +kernel
theorem cntOK_16 : cntOK 16 = true := by decide +kernel
theorem cntOK_17 : cntOK 17 = true := by decide +kernel
theorem cntOK_18 : cntOK 18 = true := by decide +kernel
theorem cntOK_19 : cntOK 19 = true := by decide +kernel
theorem cntOK_20 : cntOK 20 = true := by decide +kernel
theorem cntOK_21 : cntOK 21 = true := by decide +kernel
theorem cntOK_22 : cntOK 22 = true := by decide +kernel
theorem cntOK_23 : cntOK 23 = true := by decide +kernel
theorem cntOK_24 : cntOK 24 = true := by decide +kernel
theorem cntOK_25 : cntOK 25 = true := by decide +kernel
theorem cntOK_26 : cntOK 26 = true := by decide +kernel
theorem cntOK_27 : cntOK 27 = true := by decide +kernel
theorem cntOK_28 : cntOK 28 = true := by decide +kernel
theorem cntOK_29 : cntOK 29 = true := by decide +kernel
theorem cntOK_30 : cntOK 30 = true := by decide +kernel
theorem cntOK_31 : cntOK 31 = true := by decide +kernel
theorem cntOK_32 : cntOK 32 = true := by decide +kernel
theorem cntOK_33 : cntOK 33 = true := by decide +kernel
theorem cntOK_34 : cntOK 34 = true := by decide +kernel
theorem cntOK_35 : cntOK 35 = true := by decide +kernel
theorem cntOK_36 : cntOK 36 = true := by decide +kernel
theorem cntOK_37 : cntOK 37 = true := by decide +kernel
theorem cntOK_38 : cntOK 38 = true := by decide +kernel
theorem cntOK_39 : cntOK 39 = true := by decide +kernel
theorem cntOK_40 : cntOK 40 = true := by decide +kernel
theorem cntOK_41 : cntOK 41 = true := by decide +kernel
theorem cntOK_42 : cntOK 42 = true := by decide +kernel
theorem cntOK_43 : cntOK 43 = true := by decide +kernel
theorem cntOK_44 : cntOK 44 = true := by decide +kernel
theorem cntOK_45 : cntOK 45 = true := by decide +kernel
theorem cntOK_46 : cntOK 46 = true := by decide +kernel
theorem cntOK_47 : cntOK 47 = true := by decide +kernel
theorem cntOK_48 : cntOK 48 = true := by decide +kernel
theorem cntOK_49 : cntOK 49 = true := by decide +kernel
theorem cntOK_50 : cntOK 50 = true := by decide +kernel
theorem cntOK_51 : cntOK 51 = true := by decide +kernel
theorem cntOK_52 : cntOK 52 = true := by decide +kernel
theorem cntOK_53 : cntOK 53 = true := by decide +kernel
theorem cntOK_54 : cntOK 54 = true := by decide +kernel
theorem cntOK_55 : cntOK 55 = true := by decide +kernel
theorem cntOK_56 : cntOK 56 = true := by decide +kernel
theorem cntOK_57 : cntOK 57 = true := by decide +kernel
theorem cntOK_58 : cntOK 58 = true := by decide +kernel
theorem cntOK_59 : cntOK 59 = true := by decide +kernel
theorem cntOK_60 : cntOK 60 = true := by decide +kernel
theorem cntOK_61 : cntOK 61 = true := by decide +kernel
theorem cntOK_62 : cntOK 62 = true := by decide +kernel
theorem cntOK_63 : cntOK 63 = true := by decide +kernel

theorem cntOK_all : ∀ c ∈ List.range 64, cntOK c = true := by
  rw [show List.range 64 = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
    by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨
    cntOK_0, cntOK_1, cntOK_2, cntOK_3, cntOK_4, cntOK_5, cntOK_6, cntOK_7, cntOK_8, cntOK_9,
    cntOK_10, cntOK_11, cntOK_12, cntOK_13, cntOK_14, cntOK_15, cntOK_16, cntOK_17, cntOK_18,
    cntOK_19, cntOK_20, cntOK_21, cntOK_22, cntOK_23, cntOK_24, cntOK_25, cntOK_26, cntOK_27,
    cntOK_28, cntOK_29, cntOK_30, cntOK_31, cntOK_32, cntOK_33, cntOK_34, cntOK_35, cntOK_36,
    cntOK_37, cntOK_38, cntOK_39, cntOK_40, cntOK_41, cntOK_42, cntOK_43, cntOK_44, cntOK_45,
    cntOK_46, cntOK_47, cntOK_48, cntOK_49, cntOK_50, cntOK_51, cntOK_52, cntOK_53, cntOK_54,
    cntOK_55, cntOK_56, cntOK_57, cntOK_58, cntOK_59, cntOK_60, cntOK_61, cntOK_62, cntOK_63⟩

lemma mem_contextsW {t : ℕ × ℕ} : t ∈ contextsW ↔ IsContextW t := by
  obtain ⟨a, b⟩ := t
  simp only [contextsW, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a', -, ⟨b', -, h⟩, hc⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hc
  · intro h
    have hb : b < 256 := h.2.2.2.1
    have ha : a < 256 := lt_trans h.1 hb
    exact ⟨a, ha, ⟨b, hb, rfl⟩, h⟩

/-- The `120` vectors `w` with `Q_0(w) = 1`: the elliptic quadrics are the `Q_w` with `w` in this list. -/
def ellList : List ℕ := (List.range 256).filter fun w => quadForm 0 w

lemma ellList_length : ellList.length = 120 := card_elliptic

lemma mem_ellList {w : ℕ} : w ∈ ellList ↔ w < 256 ∧ quadForm 0 w = true := by
  simp [ellList]

/-- A context of `W(7,2)` lies in exactly `24` elliptic quadrics. -/
lemma count_elliptic {t : ℕ × ℕ} (ht : t ∈ contextsW) :
    (ellList.filter fun w => !quadForm w t.1 && !quadForm w t.2).length = 24 := by
  have hW := mem_contextsW.1 ht
  have hb : t.2 < 256 := hW.2.2.2.1
  have ha : t.1 < 256 := lt_trans hW.1 hb
  rw [WholeSpace.contexts_eq] at ht
  obtain ⟨c, hc, htc⟩ := List.mem_flatMap.1 ht
  have h := cntOK_all c hc
  simp only [cntOK, List.all_eq_true, beq_iff_eq] at h
  rw [← h t htc, ellList, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro w hw
  have hw' : w < 256 := List.mem_range.1 hw
  rw [qfast_eq (by norm_num : 0 < 256) hw', qfast_eq hw' ha, qfast_eq hw' hb]
  cases qfast 0 w <;> cases qfast w t.1 <;> cases qfast w t.2 <;> rfl

/-! ### The contexts of a quadric among the contexts of the whole space -/

lemma quadForm_xor (w a b : ℕ) :
    quadForm w (a ^^^ b) = (quadForm w a ^^ quadForm w b ^^ symp a b) := by
  rw [quadForm_eq w, quadForm_eq w a, quadForm_eq w b, quadForm_zero_xor, symp_xor_right]
  cases quadForm 0 a <;> cases quadForm 0 b <;> cases symp a b <;> cases symp w a <;>
    cases symp w b <;> rfl

lemma isContext_iff_W {w : ℕ} {t : ℕ × ℕ} :
    IsContext w t ↔ IsContextW t ∧ quadForm w t.1 = false ∧ quadForm w t.2 = false := by
  obtain ⟨a, b⟩ := t
  constructor
  · rintro ⟨h1, h2, ha, hb, -, hs⟩
    exact ⟨⟨h1, h2, ha.1, hb.2.1, hs⟩, ha.2.2, hb.2.2⟩
  · rintro ⟨⟨h1, h2, ha0, hb, hs⟩, qa, qb⟩
    have h1' : a < b := h1
    have h2' : b < a ^^^ b := h2
    have hb' : b < 256 := hb
    have ha0' : 0 < a := ha0
    refine ⟨h1, h2, ⟨ha0, by omega, qa⟩, ⟨by omega, hb, qb⟩, ⟨by omega, ?_, ?_⟩, hs⟩
    · exact Nat.xor_lt_two_pow (n := 8) (by omega) hb'
    · have qa' : quadForm w a = false := qa
      have qb' : quadForm w b = false := qb
      have hs' : symp a b = false := hs
      show quadForm w (a ^^^ b) = false
      rw [quadForm_xor, qa', qb', hs']; rfl

lemma contexts_eq_filter (w : ℕ) :
    contexts w = contextsW.filter fun t => !quadForm w t.1 && !quadForm w t.2 := by
  unfold contexts contextsW
  rw [List.filter_flatMap]
  congr 1
  funext a
  rw [List.filter_filter]
  apply List.filter_congr
  intro t _
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
  rw [isContext_iff_W]
  tauto

/-! ### The double count -/

lemma sum_ite_eq_length {β : Type*} (E : List β) (p : β → Bool) :
    (E.map fun w => if p w then 1 else 0).sum = (E.filter p).length := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    by_cases h : p a
    · simp [h, ih]; omega
    · simp [h, ih]

set_option linter.unnecessarySeqFocus false in
lemma double_count {α β : Type*} (E : List β) (L : List α) (P : β → α → Bool) (V : α → Bool)
    (k : ℕ) (h : ∀ t ∈ L, (E.filter (P · t)).length = k) :
    (E.map fun w => ((L.filter (P w)).filter V).length).sum = k * (L.filter V).length := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have ih' := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have ht := h t (List.mem_cons_self ..)
    have step : ∀ w, (((t :: L).filter (P w)).filter V).length =
        (if P w t && V t then 1 else 0) + ((L.filter (P w)).filter V).length := by
      intro w
      by_cases h1 : P w t <;> by_cases h2 : V t <;> simp [h1, h2] <;> omega
    simp only [step, List.sum_map_add]
    rw [ih']
    by_cases h2 : V t
    · simp only [h2, Bool.and_true]
      rw [sum_ite_eq_length, ht]
      simp [h2]
      ring
    · simp [h2]

/-- The numbers of violated contexts of the `120` elliptic quadrics add up to `24` times the number
of violated contexts of `W(7,2)`. -/
theorem sum_elliptic (x : ℕ → ZMod 2) :
    (ellList.map fun w => numViolated w x).sum = 24 * numViolatedW x := by
  simp only [numViolated, numViolatedW, contexts_eq_filter]
  exact double_count ellList contextsW (fun w t => !quadForm w t.1 && !quadForm w t.2)
    (fun t => decide (Violated x t)) 24 fun t ht => count_elliptic ht

/-! ### The theorem of the paper, given the lower bound for one elliptic quadric -/

/-- The lower bound for the elliptic quadric `Q_17`. In the paper this is the computer-assisted
part of the theorem on the elliptic quadric: it is established by a search with an integer
certificate and a separately written checker, and a second time by the section census, but it is
not formalised. -/
def EllipticLowerBound : Prop := 315 ≤ degree 17

/-- Given the lower bound, every elliptic quadric has contextuality degree exactly `315`. -/
theorem degree_elliptic_eq (hE : EllipticLowerBound) {w : ℕ} (hw : w < 256)
    (h : quadForm 0 w = true) : degree w = 315 := by
  apply le_antisymm (degree_elliptic_le hw h)
  rw [degree_eq_of_type (w := 17) (by norm_num) hw (by rw [h]; decide)]
  exact hE

/-- Given the lower bound, every assignment of `W(7,2)` violates at least `1575` contexts. -/
theorem le_numViolatedW (hE : EllipticLowerBound) (x : ℕ → ZMod 2) : 1575 ≤ numViolatedW x := by
  have hs := sum_elliptic x
  have hl : 315 * ellList.length ≤ (ellList.map fun w => numViolated w x).sum := by
    apply Q8Plus.length_le_sum
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_ellList.1 hw
    rw [← degree_elliptic_eq hE hw1 hw2]
    exact degree_le_numViolated w x
  rw [ellList_length, hs] at hl
  omega

/-- **Given the lower bound, the four-qubit space `W(7,2)` has contextuality degree `1575`.** -/
theorem degreeW_eq (hE : EllipticLowerBound) : degreeW = 1575 := by
  apply le_antisymm degreeW_le
  exact le_csInf ⟨_, ⟨fun _ => 0, rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact le_numViolatedW hE x)

end Contextuality.Pauli
