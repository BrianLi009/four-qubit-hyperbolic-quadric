/-
Released under the MIT license (see LICENSE).
-/
import QuadricDegree.Elliptic

/-!
# The elliptic quadric: reduction to one parabolic section

Let `E = Q_17` be the elliptic quadric. For a vector `p` with `Q_17(p) = 1` the *section* `S_p`
consists of the contexts of `E` whose points commute with `p`; there are `136` sections. This file
formalises the first two steps of the reduction lemma of the section census:

* `sum_sections`: every context of `E` lies in exactly `40` sections, so an assignment with at most
  `314` violated contexts violates at most `92` contexts of some section (`exists_section_le`,
  since `40 · 314 < 136 · 93`);
* `numViolated_refl`, `secViolated_refl`: a reflection `t_r` with `Q_17(r) = 1` preserves `E`, and
  with the sign correction of `Transport.lean` it carries assignments to assignments with the same
  number of violated contexts, moving the section `S_q` to `S_{t_r q}`; the reflections connect all
  sections (`chain`).

Consequently (`ellipticLowerBound_of_section`) the lower bound `315 ≤ degree 17` follows from the
statement that **every assignment that violates at most `92` contexts of the one section `S_17`
violates at least `315` contexts of `E`**. That statement is what the census and the completion
bounds of the paper establish by computation; it is not formalised.
-/

namespace Contextuality.Pauli

/-! ### Reflections -/

/-- If `Q_w(r) = 1`, the transvection `t_r` preserves the quadric `Q_w`. -/
lemma quadForm_refl {w r : ℕ} (hr : quadForm w r = true) (v : ℕ) :
    quadForm w (tv r v) = quadForm w v := by
  rw [quadForm_eq w r] at hr
  rw [quadForm_eq w, quadForm_eq w v]
  simp only [tv]
  cases hv : symp v r
  · simp
  · simp only [ite_true, quadForm_zero_xor, symp_xor_right, hv]
    revert hr
    cases quadForm 0 r <;> cases symp w r <;> cases quadForm 0 v <;> cases symp w v <;> simp

lemma contexts_perm_refl {w r : ℕ} (hr : r < 256) (h : quadForm w r = true) :
    ((contexts w).map (G r)).Perm (contexts w) := by
  apply (List.perm_ext_iff_of_nodup ?_ (contexts_nodup _)).2
  · intro t
    simp only [List.mem_map, mem_contexts]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact isContext_G (quadForm_refl h) hr hs
    · intro ht
      exact ⟨G r t, isContext_G (quadForm_refl h) hr ht, G_G ht⟩
  · exact (contexts_nodup w).map_on fun s hs s' hs' e => by
      rw [← G_G (mem_contexts.1 hs), e, G_G (mem_contexts.1 hs')]

/-- A reflection carries an assignment of `Q_w` to one with the same number of violated contexts. -/
theorem numViolated_refl {w r : ℕ} (hr : r < 256) (h : quadForm w r = true) (y : ℕ → ZMod 2) :
    numViolated w y = numViolated w (pull r y) := by
  unfold numViolated
  rw [← ((contexts_perm_refl hr h).filter _).length_eq, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro t ht
  simp only [Function.comp, decide_eq_decide]
  exact violated_G r y (mem_contexts.1 ht)

/-! ### Sections -/

/-- Both points of the context `t` commute with `p` (then so does the third). -/
def perpB (p : ℕ) (t : ℕ × ℕ) : Bool := !symp t.1 p && !symp t.2 p

/-- The number of contexts of the section `S_p` of `Q_w` violated by `x`. -/
def secViolated (w p : ℕ) (x : ℕ → ZMod 2) : ℕ :=
  (((contexts w).filter (perpB p)).filter (Violated x ·)).length

lemma perpB_G (r q : ℕ) (t : ℕ × ℕ) : perpB (tv r q) (G r t) = perpB q t := by
  obtain ⟨a, b⟩ := t
  have e1 : symp (tv r a) (tv r q) = symp a q := symp_tv_tv r a q
  have e2 : symp (tv r b) (tv r q) = symp b q := symp_tv_tv r b q
  simp only [G]
  rcases norm3_cases (tv r a) (tv r b) with c | c | c | c | c | c <;> rw [c] <;>
    simp only [perpB, symp_xor_left, e1, e2] <;>
    cases symp a q <;> cases symp b q <;> rfl

/-- A reflection `t_r` moves the section `S_q` to the section `S_{t_r q}`. -/
theorem secViolated_refl {w r : ℕ} (hr : r < 256) (h : quadForm w r = true) (q : ℕ)
    (y : ℕ → ZMod 2) : secViolated w (tv r q) y = secViolated w q (pull r y) := by
  unfold secViolated
  rw [← (((contexts_perm_refl hr h).filter _).filter _).length_eq, List.filter_map,
    List.filter_map, List.length_map]
  congr 1
  have e : (fun t => perpB (tv r q) (G r t)) = perpB q := funext fun t => perpB_G r q t
  simp only [Function.comp_def, e]
  apply List.filter_congr
  intro t ht
  simp only [decide_eq_decide]
  exact violated_G r y (mem_contexts.1 (List.mem_filter.1 ht).1)

/-- If the sections `S_p` and `S_q` belong to anticommuting vectors, a reflection exchanges them. -/
lemma sec_move {w p q : ℕ} (hp : p < 256) (hq : q < 256) (hQp : quadForm w p = true)
    (hQq : quadForm w q = true) (hpq : symp p q = true) (y : ℕ → ZMod 2) :
    ∃ y', numViolated w y' = numViolated w y ∧ secViolated w q y' = secViolated w p y := by
  have hr : p ^^^ q < 256 := Nat.xor_lt_two_pow (n := 8) hp hq
  have hQ : quadForm w (p ^^^ q) = true := by rw [quadForm_xor, hQp, hQq, hpq]; rfl
  have ht : tv (p ^^^ q) q = p := by
    have hs : symp q (p ^^^ q) = true := by
      rw [symp_xor_right, symp_self, symp_comm q p, hpq]; rfl
    simp only [tv, hs, ite_true]
    exact xor_xor_cancel_mid q p
  refine ⟨pull (p ^^^ q) y, (numViolated_refl hr hQ y).symm, ?_⟩
  rw [← secViolated_refl hr hQ q y, ht]

/-! ### Every context of `Q_17` lies in `40` sections -/

/-- The vectors `p` with `Q_w(p) = 1`: the sections of `Q_w`. -/
def secList (w : ℕ) : List ℕ := (List.range 256).filter fun p => quadForm w p

theorem secList_length : (secList 17).length = 136 := by decide +kernel

/-- The symplectic form, computed with bit operations. -/
def sfast (u v : ℕ) : Bool := qfast u v != qfast 0 v

lemma sfast_eq {u v : ℕ} (hu : u < 256) (hv : v < 256) : symp u v = sfast u v := by
  rw [sfast, ← qfast_eq hu hv, ← qfast_eq (by norm_num : 0 < 256) hv, quadForm_eq u v]
  cases quadForm 0 v <;> cases symp u v <;> rfl

def secOK (c : ℕ) : Bool := (Elliptic.cchunk c).all fun t =>
  ((List.range 256).filter fun p => qfast 17 p && !sfast t.1 p && !sfast t.2 p).length == 40

theorem secOK_0 : secOK 0 = true := by decide +kernel
theorem secOK_1 : secOK 1 = true := by decide +kernel
theorem secOK_2 : secOK 2 = true := by decide +kernel
theorem secOK_3 : secOK 3 = true := by decide +kernel
theorem secOK_4 : secOK 4 = true := by decide +kernel
theorem secOK_5 : secOK 5 = true := by decide +kernel
theorem secOK_6 : secOK 6 = true := by decide +kernel
theorem secOK_7 : secOK 7 = true := by decide +kernel
theorem secOK_8 : secOK 8 = true := by decide +kernel
theorem secOK_9 : secOK 9 = true := by decide +kernel
theorem secOK_10 : secOK 10 = true := by decide +kernel
theorem secOK_11 : secOK 11 = true := by decide +kernel
theorem secOK_12 : secOK 12 = true := by decide +kernel
theorem secOK_13 : secOK 13 = true := by decide +kernel
theorem secOK_14 : secOK 14 = true := by decide +kernel
theorem secOK_15 : secOK 15 = true := by decide +kernel
theorem secOK_16 : secOK 16 = true := by decide +kernel
theorem secOK_17 : secOK 17 = true := by decide +kernel
theorem secOK_18 : secOK 18 = true := by decide +kernel
theorem secOK_19 : secOK 19 = true := by decide +kernel
theorem secOK_20 : secOK 20 = true := by decide +kernel
theorem secOK_21 : secOK 21 = true := by decide +kernel
theorem secOK_22 : secOK 22 = true := by decide +kernel
theorem secOK_23 : secOK 23 = true := by decide +kernel
theorem secOK_24 : secOK 24 = true := by decide +kernel
theorem secOK_25 : secOK 25 = true := by decide +kernel
theorem secOK_26 : secOK 26 = true := by decide +kernel
theorem secOK_27 : secOK 27 = true := by decide +kernel
theorem secOK_28 : secOK 28 = true := by decide +kernel
theorem secOK_29 : secOK 29 = true := by decide +kernel
theorem secOK_30 : secOK 30 = true := by decide +kernel
theorem secOK_31 : secOK 31 = true := by decide +kernel
theorem secOK_32 : secOK 32 = true := by decide +kernel
theorem secOK_33 : secOK 33 = true := by decide +kernel
theorem secOK_34 : secOK 34 = true := by decide +kernel
theorem secOK_35 : secOK 35 = true := by decide +kernel
theorem secOK_36 : secOK 36 = true := by decide +kernel
theorem secOK_37 : secOK 37 = true := by decide +kernel
theorem secOK_38 : secOK 38 = true := by decide +kernel
theorem secOK_39 : secOK 39 = true := by decide +kernel
theorem secOK_40 : secOK 40 = true := by decide +kernel
theorem secOK_41 : secOK 41 = true := by decide +kernel
theorem secOK_42 : secOK 42 = true := by decide +kernel
theorem secOK_43 : secOK 43 = true := by decide +kernel
theorem secOK_44 : secOK 44 = true := by decide +kernel
theorem secOK_45 : secOK 45 = true := by decide +kernel
theorem secOK_46 : secOK 46 = true := by decide +kernel
theorem secOK_47 : secOK 47 = true := by decide +kernel
theorem secOK_48 : secOK 48 = true := by decide +kernel
theorem secOK_49 : secOK 49 = true := by decide +kernel
theorem secOK_50 : secOK 50 = true := by decide +kernel
theorem secOK_51 : secOK 51 = true := by decide +kernel
theorem secOK_52 : secOK 52 = true := by decide +kernel
theorem secOK_53 : secOK 53 = true := by decide +kernel
theorem secOK_54 : secOK 54 = true := by decide +kernel
theorem secOK_55 : secOK 55 = true := by decide +kernel
theorem secOK_56 : secOK 56 = true := by decide +kernel
theorem secOK_57 : secOK 57 = true := by decide +kernel
theorem secOK_58 : secOK 58 = true := by decide +kernel
theorem secOK_59 : secOK 59 = true := by decide +kernel
theorem secOK_60 : secOK 60 = true := by decide +kernel
theorem secOK_61 : secOK 61 = true := by decide +kernel
theorem secOK_62 : secOK 62 = true := by decide +kernel
theorem secOK_63 : secOK 63 = true := by decide +kernel

theorem secOK_all : ∀ c ∈ List.range 64, secOK c = true := by
  rw [show List.range 64 = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
    by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨
    secOK_0, secOK_1, secOK_2, secOK_3, secOK_4, secOK_5, secOK_6, secOK_7, secOK_8, secOK_9,
    secOK_10, secOK_11, secOK_12, secOK_13, secOK_14, secOK_15, secOK_16, secOK_17, secOK_18,
    secOK_19, secOK_20, secOK_21, secOK_22, secOK_23, secOK_24, secOK_25, secOK_26, secOK_27,
    secOK_28, secOK_29, secOK_30, secOK_31, secOK_32, secOK_33, secOK_34, secOK_35, secOK_36,
    secOK_37, secOK_38, secOK_39, secOK_40, secOK_41, secOK_42, secOK_43, secOK_44, secOK_45,
    secOK_46, secOK_47, secOK_48, secOK_49, secOK_50, secOK_51, secOK_52, secOK_53, secOK_54,
    secOK_55, secOK_56, secOK_57, secOK_58, secOK_59, secOK_60, secOK_61, secOK_62, secOK_63⟩

/-- A context of `Q_17` lies in exactly `40` sections. -/
lemma count_sections {t : ℕ × ℕ} (ht : t ∈ contexts 17) :
    ((secList 17).filter fun p => perpB p t).length = 40 := by
  have hW := mem_contexts.1 ht
  have ha : t.1 < 256 := hW.2.2.1.2.1
  have hb : t.2 < 256 := hW.2.2.2.1.2.1
  rw [Elliptic.contexts_eq] at ht
  obtain ⟨c, hc, htc⟩ := List.mem_flatMap.1 ht
  have h := secOK_all c hc
  simp only [secOK, List.all_eq_true, beq_iff_eq] at h
  rw [← h t htc, secList, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  have hp' : p < 256 := List.mem_range.1 hp
  rw [perpB, sfast_eq ha hp', sfast_eq hb hp', qfast_eq (by norm_num : 17 < 256) hp']
  cases qfast 17 p <;> cases sfast t.1 p <;> cases sfast t.2 p <;> rfl

/-- The numbers of violated contexts of the `136` sections add up to `40` times the number of
violated contexts of the quadric. -/
theorem sum_sections (x : ℕ → ZMod 2) :
    ((secList 17).map fun p => secViolated 17 p x).sum = 40 * numViolated 17 x := by
  simp only [secViolated, numViolated]
  exact double_count (secList 17) (contexts 17) (fun p t => perpB p t)
    (fun t => decide (Violated x t)) 40 fun t ht => count_sections ht

/-- An assignment with at most `314` violated contexts violates at most `92` contexts of some
section, since `40 · 314 < 136 · 93`. -/
theorem exists_section_le (x : ℕ → ZMod 2) (hx : numViolated 17 x ≤ 314) :
    ∃ p ∈ secList 17, secViolated 17 p x ≤ 92 := by
  by_contra hc
  simp only [not_exists, not_and, not_le] at hc
  have hl := Q8Plus.length_le_sum 93 (secList 17) (fun p => secViolated 17 p x)
    fun p hp => hc p hp
  rw [sum_sections, secList_length] at hl
  omega

/-! ### The reflections connect the sections -/

/-- Every section is the section of `17`, or anticommutes with it, or anticommutes with a section
that anticommutes with it. -/
theorem chain : ∀ p ∈ List.range 256, quadForm 17 p = true →
    p = 17 ∨ symp p 17 = true ∨
      ∃ q ∈ List.range 256, quadForm 17 q = true ∧ symp p q = true ∧ symp q 17 = true := by
  decide +kernel

/-- **Reduction to one section.** The lower bound for the elliptic quadric follows from the
statement that every assignment with at most `92` violated contexts in the section `S_17` violates
at least `315` contexts. -/
theorem ellipticLowerBound_of_section
    (h : ∀ x : ℕ → ZMod 2, secViolated 17 17 x ≤ 92 → 315 ≤ numViolated 17 x) :
    EllipticLowerBound := by
  unfold EllipticLowerBound degree
  refine le_csInf ⟨_, ⟨fun _ => 0, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  by_contra hlt
  have hx : numViolated 17 x ≤ 314 := by omega
  obtain ⟨p, hp, hp92⟩ := exists_section_le x hx
  have hp' := List.mem_filter.1 hp
  have hp256 : p < 256 := List.mem_range.1 hp'.1
  have hQp : quadForm 17 p = true := by simpa using hp'.2
  have h17 : quadForm 17 17 = true := by decide +kernel
  have key : ∃ y, numViolated 17 y = numViolated 17 x ∧ secViolated 17 17 y ≤ 92 := by
    rcases chain p hp'.1 hQp with rfl | hs | ⟨q, hq, hQq, hpq, hq17⟩
    · exact ⟨x, rfl, hp92⟩
    · obtain ⟨y, hy1, hy2⟩ := sec_move hp256 (by norm_num) hQp h17 hs x
      exact ⟨y, hy1, by rw [hy2]; exact hp92⟩
    · have hq256 : q < 256 := List.mem_range.1 hq
      obtain ⟨y, hy1, hy2⟩ := sec_move hp256 hq256 hQp hQq hpq x
      obtain ⟨z, hz1, hz2⟩ := sec_move hq256 (by norm_num) hQq h17 hq17 y
      exact ⟨z, by rw [hz1, hy1], by rw [hz2, hy2]; exact hp92⟩
  obtain ⟨y, hy1, hy2⟩ := key
  have := h y hy2
  omega

end Contextuality.Pauli
