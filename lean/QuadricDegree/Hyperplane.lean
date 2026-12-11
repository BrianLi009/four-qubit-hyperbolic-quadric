/-
Released under the MIT license (see LICENSE).
-/
import QuadricDegree.Sections

/-!
# The elliptic quadric: reduction to one hyperplane of one section, and the gauge

`Sections.lean` reduces the lower bound for the elliptic quadric `E = Q_17` to the assignments with
at most `92` violated contexts in the section `S = S_17`. This file formalises the remaining parts
of the reduction lemma of the section census.

* A *hyperplane* of `S` consists of the contexts of `S` whose points commute with a point `u` of
  `S`; there are `63` of them. Every context of `S` lies in exactly `15` hyperplanes
  (`sum_hyperplanes`), so an assignment with at most `92` violated contexts in `S` violates at
  most `21` contexts of some hyperplane (`exists_hyperplane_le`, since `15 · 92 < 63 · 22`).
* The reflections `t_r` with `Q_17(r) = 1` and `r ⊥ 17` fix `S`, and they connect the hyperplanes
  (`hchain`).
* Adding a linear functional `v ↦ B(v, c)` to an assignment changes no violated context
  (`violated_gauge`).

Consequently (`ellipticLowerBound_of_hyperplane`) the lower bound `315 ≤ degree 17` follows from
the statement that **every assignment with at most `21` violated contexts in the hyperplane of the
point `2` of `S`, and at most `92` in `S`, violates at least `315` contexts of `E`**.
-/

namespace Contextuality.Pauli

/-! ### The gauge -/

/-- The assignment `x` plus the linear functional `v ↦ B(v, c)`. -/
def gauge (c : ℕ) (x : ℕ → ZMod 2) : ℕ → ZMod 2 := fun v => x v + b2 (symp v c)

/-- Adding a linear functional changes no violated context. -/
theorem violated_gauge (c : ℕ) (x : ℕ → ZMod 2) (t : ℕ × ℕ) :
    Violated (gauge c x) t ↔ Violated x t := by
  obtain ⟨a, b⟩ := t
  simp only [Violated, gauge, symp_xor_left, b2_xor]
  generalize x a = X1
  generalize x b = X2
  generalize x (a ^^^ b) = X3
  generalize b2 (symp a c) = S1
  generalize b2 (symp b c) = S2
  generalize negBit a b = N
  revert X1 X2 X3 S1 S2 N; decide

theorem numViolated_gauge (w c : ℕ) (x : ℕ → ZMod 2) :
    numViolated w (gauge c x) = numViolated w x := by
  unfold numViolated
  congr 1
  exact List.filter_congr fun t _ => by simp only [decide_eq_decide]; exact violated_gauge c x t

/-! ### Hyperplanes of a section -/

/-- The number of contexts of the hyperplane of `u` in the section `S_p` of `Q_w` violated by `x`. -/
def hypViolated (w p u : ℕ) (x : ℕ → ZMod 2) : ℕ :=
  ((((contexts w).filter (perpB p)).filter (perpB u)).filter (Violated x ·)).length

theorem secViolated_gauge (w p c : ℕ) (x : ℕ → ZMod 2) :
    secViolated w p (gauge c x) = secViolated w p x := by
  unfold secViolated
  congr 1
  exact List.filter_congr fun t _ => by simp only [decide_eq_decide]; exact violated_gauge c x t

theorem hypViolated_gauge (w p u c : ℕ) (x : ℕ → ZMod 2) :
    hypViolated w p u (gauge c x) = hypViolated w p u x := by
  unfold hypViolated
  congr 1
  exact List.filter_congr fun t _ => by simp only [decide_eq_decide]; exact violated_gauge c x t

/-- A reflection `t_r` moves the hyperplane of `u` in `S_q` to the hyperplane of `t_r u` in
`S_{t_r q}`. -/
theorem hypViolated_refl {w r : ℕ} (hr : r < 256) (h : quadForm w r = true) (q u : ℕ)
    (y : ℕ → ZMod 2) :
    hypViolated w (tv r q) (tv r u) y = hypViolated w q u (pull r y) := by
  unfold hypViolated
  rw [← ((((contexts_perm_refl hr h).filter _).filter _).filter _).length_eq, List.filter_map,
    List.filter_map, List.filter_map, List.length_map]
  congr 1
  have e1 : (fun t => perpB (tv r q) (G r t)) = perpB q := funext fun t => perpB_G r q t
  have e2 : (fun t => perpB (tv r u) (G r t)) = perpB u := funext fun t => perpB_G r u t
  simp only [Function.comp_def, e1, e2]
  apply List.filter_congr
  intro t ht
  simp only [decide_eq_decide]
  exact violated_G r y (mem_contexts.1 (List.mem_filter.1 (List.mem_filter.1 ht).1).1)

/-- The points of the section `S_17`: the hyperplanes of the section. -/
def hypList : List ℕ := (List.range 256).filter fun u => decide (0 < u) && !quadForm 17 u && !symp u 17

theorem hypList_length : hypList.length = 63 := by decide +kernel

lemma mem_hypList {u : ℕ} :
    u ∈ hypList ↔ u < 256 ∧ 0 < u ∧ quadForm 17 u = false ∧ symp u 17 = false := by
  simp [hypList, and_assoc]

/-- Two hyperplanes of `S_17` whose points anticommute are exchanged by a reflection that fixes
`S_17`. -/
lemma hyp_move {u v : ℕ} (hu : u ∈ hypList) (hv : v ∈ hypList) (huv : symp u v = true)
    (y : ℕ → ZMod 2) :
    ∃ y', numViolated 17 y' = numViolated 17 y ∧ secViolated 17 17 y' = secViolated 17 17 y ∧
      hypViolated 17 17 v y' = hypViolated 17 17 u y := by
  obtain ⟨hu256, -, hQu, hu17⟩ := mem_hypList.1 hu
  obtain ⟨hv256, -, hQv, hv17⟩ := mem_hypList.1 hv
  have hr : u ^^^ v < 256 := Nat.xor_lt_two_pow (n := 8) hu256 hv256
  have hQ : quadForm 17 (u ^^^ v) = true := by rw [quadForm_xor, hQu, hQv, huv]; rfl
  have h17 : tv (u ^^^ v) 17 = 17 := by
    have hs : symp 17 (u ^^^ v) = false := by
      rw [symp_xor_right, symp_comm 17 u, symp_comm 17 v, hu17, hv17]; rfl
    simp [tv, hs]
  have ht : tv (u ^^^ v) v = u := by
    have hs : symp v (u ^^^ v) = true := by
      rw [symp_xor_right, symp_self, symp_comm v u, huv]; rfl
    simp only [tv, hs, ite_true]
    exact xor_xor_cancel_mid v u
  refine ⟨pull (u ^^^ v) y, (numViolated_refl hr hQ y).symm, ?_, ?_⟩
  · have := secViolated_refl hr hQ 17 y
    rw [h17] at this
    exact this.symm
  · have := hypViolated_refl hr hQ 17 v y
    rw [h17, ht] at this
    exact this.symm

/-! ### Every context of `S_17` lies in `15` hyperplanes -/

def hypOK (c : ℕ) : Bool := (Elliptic.cchunk c).all fun t =>
  (sfast t.1 17 || sfast t.2 17) ||
    ((List.range 256).filter fun u =>
      decide (0 < u) && !qfast 17 u && !sfast u 17 && (!sfast t.1 u && !sfast t.2 u)).length == 15

theorem hypOK_0 : hypOK 0 = true := by decide +kernel
theorem hypOK_1 : hypOK 1 = true := by decide +kernel
theorem hypOK_2 : hypOK 2 = true := by decide +kernel
theorem hypOK_3 : hypOK 3 = true := by decide +kernel
theorem hypOK_4 : hypOK 4 = true := by decide +kernel
theorem hypOK_5 : hypOK 5 = true := by decide +kernel
theorem hypOK_6 : hypOK 6 = true := by decide +kernel
theorem hypOK_7 : hypOK 7 = true := by decide +kernel
theorem hypOK_8 : hypOK 8 = true := by decide +kernel
theorem hypOK_9 : hypOK 9 = true := by decide +kernel
theorem hypOK_10 : hypOK 10 = true := by decide +kernel
theorem hypOK_11 : hypOK 11 = true := by decide +kernel
theorem hypOK_12 : hypOK 12 = true := by decide +kernel
theorem hypOK_13 : hypOK 13 = true := by decide +kernel
theorem hypOK_14 : hypOK 14 = true := by decide +kernel
theorem hypOK_15 : hypOK 15 = true := by decide +kernel
theorem hypOK_16 : hypOK 16 = true := by decide +kernel
theorem hypOK_17 : hypOK 17 = true := by decide +kernel
theorem hypOK_18 : hypOK 18 = true := by decide +kernel
theorem hypOK_19 : hypOK 19 = true := by decide +kernel
theorem hypOK_20 : hypOK 20 = true := by decide +kernel
theorem hypOK_21 : hypOK 21 = true := by decide +kernel
theorem hypOK_22 : hypOK 22 = true := by decide +kernel
theorem hypOK_23 : hypOK 23 = true := by decide +kernel
theorem hypOK_24 : hypOK 24 = true := by decide +kernel
theorem hypOK_25 : hypOK 25 = true := by decide +kernel
theorem hypOK_26 : hypOK 26 = true := by decide +kernel
theorem hypOK_27 : hypOK 27 = true := by decide +kernel
theorem hypOK_28 : hypOK 28 = true := by decide +kernel
theorem hypOK_29 : hypOK 29 = true := by decide +kernel
theorem hypOK_30 : hypOK 30 = true := by decide +kernel
theorem hypOK_31 : hypOK 31 = true := by decide +kernel
theorem hypOK_32 : hypOK 32 = true := by decide +kernel
theorem hypOK_33 : hypOK 33 = true := by decide +kernel
theorem hypOK_34 : hypOK 34 = true := by decide +kernel
theorem hypOK_35 : hypOK 35 = true := by decide +kernel
theorem hypOK_36 : hypOK 36 = true := by decide +kernel
theorem hypOK_37 : hypOK 37 = true := by decide +kernel
theorem hypOK_38 : hypOK 38 = true := by decide +kernel
theorem hypOK_39 : hypOK 39 = true := by decide +kernel
theorem hypOK_40 : hypOK 40 = true := by decide +kernel
theorem hypOK_41 : hypOK 41 = true := by decide +kernel
theorem hypOK_42 : hypOK 42 = true := by decide +kernel
theorem hypOK_43 : hypOK 43 = true := by decide +kernel
theorem hypOK_44 : hypOK 44 = true := by decide +kernel
theorem hypOK_45 : hypOK 45 = true := by decide +kernel
theorem hypOK_46 : hypOK 46 = true := by decide +kernel
theorem hypOK_47 : hypOK 47 = true := by decide +kernel
theorem hypOK_48 : hypOK 48 = true := by decide +kernel
theorem hypOK_49 : hypOK 49 = true := by decide +kernel
theorem hypOK_50 : hypOK 50 = true := by decide +kernel
theorem hypOK_51 : hypOK 51 = true := by decide +kernel
theorem hypOK_52 : hypOK 52 = true := by decide +kernel
theorem hypOK_53 : hypOK 53 = true := by decide +kernel
theorem hypOK_54 : hypOK 54 = true := by decide +kernel
theorem hypOK_55 : hypOK 55 = true := by decide +kernel
theorem hypOK_56 : hypOK 56 = true := by decide +kernel
theorem hypOK_57 : hypOK 57 = true := by decide +kernel
theorem hypOK_58 : hypOK 58 = true := by decide +kernel
theorem hypOK_59 : hypOK 59 = true := by decide +kernel
theorem hypOK_60 : hypOK 60 = true := by decide +kernel
theorem hypOK_61 : hypOK 61 = true := by decide +kernel
theorem hypOK_62 : hypOK 62 = true := by decide +kernel
theorem hypOK_63 : hypOK 63 = true := by decide +kernel

theorem hypOK_all : ∀ c ∈ List.range 64, hypOK c = true := by
  rw [show List.range 64 = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
    by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨
    hypOK_0, hypOK_1, hypOK_2, hypOK_3, hypOK_4, hypOK_5, hypOK_6, hypOK_7, hypOK_8, hypOK_9,
    hypOK_10, hypOK_11, hypOK_12, hypOK_13, hypOK_14, hypOK_15, hypOK_16, hypOK_17, hypOK_18,
    hypOK_19, hypOK_20, hypOK_21, hypOK_22, hypOK_23, hypOK_24, hypOK_25, hypOK_26, hypOK_27,
    hypOK_28, hypOK_29, hypOK_30, hypOK_31, hypOK_32, hypOK_33, hypOK_34, hypOK_35, hypOK_36,
    hypOK_37, hypOK_38, hypOK_39, hypOK_40, hypOK_41, hypOK_42, hypOK_43, hypOK_44, hypOK_45,
    hypOK_46, hypOK_47, hypOK_48, hypOK_49, hypOK_50, hypOK_51, hypOK_52, hypOK_53, hypOK_54,
    hypOK_55, hypOK_56, hypOK_57, hypOK_58, hypOK_59, hypOK_60, hypOK_61, hypOK_62, hypOK_63⟩

/-- A context of the section `S_17` lies in exactly `15` hyperplanes. -/
lemma count_hyperplanes {t : ℕ × ℕ} (ht : t ∈ (contexts 17).filter (perpB 17)) :
    (hypList.filter fun u => perpB u t).length = 15 := by
  obtain ⟨ht, hp⟩ := List.mem_filter.1 ht
  have hW := mem_contexts.1 ht
  have ha : t.1 < 256 := hW.2.2.1.2.1
  have hb : t.2 < 256 := hW.2.2.2.1.2.1
  rw [Elliptic.contexts_eq] at ht
  obtain ⟨c, hc, htc⟩ := List.mem_flatMap.1 ht
  have h := hypOK_all c hc
  simp only [hypOK, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  have h17 : (17 : ℕ) < 256 := by norm_num
  rw [perpB, sfast_eq ha h17, sfast_eq hb h17] at hp
  rcases h t htc with hbad | hgood
  · exfalso
    revert hp hbad
    cases sfast t.1 17 <;> cases sfast t.2 17 <;> simp
  · rw [← hgood, hypList, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro u hu
    have hu' : u < 256 := List.mem_range.1 hu
    rw [perpB, sfast_eq ha hu', sfast_eq hb hu', qfast_eq h17 hu', sfast_eq hu' h17]
    cases decide (0 < u) <;> cases qfast 17 u <;> cases sfast u 17 <;> cases sfast t.1 u <;>
      cases sfast t.2 u <;> rfl

/-- The numbers of violated contexts of the `63` hyperplanes of `S_17` add up to `15` times the
number of violated contexts of `S_17`. -/
theorem sum_hyperplanes (x : ℕ → ZMod 2) :
    (hypList.map fun u => hypViolated 17 17 u x).sum = 15 * secViolated 17 17 x := by
  simp only [hypViolated, secViolated]
  exact double_count hypList ((contexts 17).filter (perpB 17)) (fun u t => perpB u t)
    (fun t => decide (Violated x t)) 15 fun t ht => count_hyperplanes ht

/-- An assignment with at most `92` violated contexts in `S_17` violates at most `21` contexts of
some hyperplane, since `15 · 92 < 63 · 22`. -/
theorem exists_hyperplane_le (x : ℕ → ZMod 2) (hx : secViolated 17 17 x ≤ 92) :
    ∃ u ∈ hypList, hypViolated 17 17 u x ≤ 21 := by
  by_contra hc
  simp only [not_exists, not_and, not_le] at hc
  have hl := Q8Plus.length_le_sum 22 hypList (fun u => hypViolated 17 17 u x) fun u hu => hc u hu
  rw [sum_hyperplanes, hypList_length] at hl
  omega

/-- Every hyperplane is the hyperplane of the point `2`, or its point anticommutes with `2`, or it
anticommutes with a point that anticommutes with `2`. -/
theorem hchain : ∀ u ∈ hypList,
    u = 2 ∨ symp u 2 = true ∨ ∃ q ∈ hypList, symp u q = true ∧ symp q 2 = true := by
  decide +kernel

theorem two_mem_hypList : 2 ∈ hypList := by decide +kernel

/-- **Reduction to one hyperplane.** -/
theorem section_of_hyperplane
    (h : ∀ x : ℕ → ZMod 2, hypViolated 17 17 2 x ≤ 21 → secViolated 17 17 x ≤ 92 →
      315 ≤ numViolated 17 x)
    (x : ℕ → ZMod 2) (hx : secViolated 17 17 x ≤ 92) : 315 ≤ numViolated 17 x := by
  obtain ⟨u, hu, hu21⟩ := exists_hyperplane_le x hx
  have key : ∃ y, numViolated 17 y = numViolated 17 x ∧ secViolated 17 17 y ≤ 92 ∧
      hypViolated 17 17 2 y ≤ 21 := by
    rcases hchain u hu with rfl | hs | ⟨q, hq, huq, hq2⟩
    · exact ⟨x, rfl, hx, hu21⟩
    · obtain ⟨y, hy1, hy2, hy3⟩ := hyp_move hu two_mem_hypList hs x
      exact ⟨y, hy1, by rw [hy2]; exact hx, by rw [hy3]; exact hu21⟩
    · obtain ⟨y, hy1, hy2, hy3⟩ := hyp_move hu hq huq x
      obtain ⟨z, hz1, hz2, hz3⟩ := hyp_move hq two_mem_hypList hq2 y
      exact ⟨z, by rw [hz1, hy1], by rw [hz2, hy2]; exact hx, by rw [hz3, hy3]; exact hu21⟩
  obtain ⟨y, hy1, hy2, hy3⟩ := key
  rw [← hy1]
  exact h y hy3 hy2

/-- The lower bound for the elliptic quadric follows from the statement that every assignment with
at most `21` violated contexts in one hyperplane of one section, and at most `92` in that section,
violates at least `315` contexts. -/
theorem ellipticLowerBound_of_hyperplane
    (h : ∀ x : ℕ → ZMod 2, hypViolated 17 17 2 x ≤ 21 → secViolated 17 17 x ≤ 92 →
      315 ≤ numViolated 17 x) : EllipticLowerBound :=
  ellipticLowerBound_of_section (section_of_hyperplane h)

end Contextuality.Pauli
