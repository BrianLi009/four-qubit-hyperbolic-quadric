/-
Released under the MIT license (see LICENSE).
-/
import QuadricDegree.Q8Plus
import Mathlib.Tactic.IntervalCases

/-!
# Optimal assignments of the real quadric on the doilies of the cover

`QuadricDegree/Q8Plus.lean` proves that every assignment violates at least three contexts of each of
the `2520` doilies of the cover, and that these doilies contain every context `24` times. Here we
draw the consequences for an assignment `x` that violates exactly `315` contexts:

* `doily_eq_three`: `x` violates exactly three contexts of every doily of the cover;
* `ruling_of_optimal`: the three violated contexts of a doily lie in one of its ten grids, and each
  of the other nine grids contains exactly one of them;
* `optimal_of_three`: conversely, an assignment that violates exactly three contexts of every doily
  of the cover violates exactly `315` contexts.

This is the proposition of the paper on the optimal assignments, for the doilies of the cover.
(The paper adds that the three contexts are pairwise disjoint: two contexts of a grid that meet lie
together in a second grid, which would then contain two violated contexts.)
-/

namespace Contextuality.Pauli.Q8Plus

/-- The doilies of the cover contain every context `24` times: the double count. -/
lemma sum_doilies (x : ℕ → ZMod 2) :
    (doilies.map fun D => (D.map fun k => viol x (ofKey k)).sum).sum = mult * numViolated 0 x := by
  have e1 : (doilies.map fun D => (D.map fun k => viol x (ofKey k)).sum).sum =
      (doilies.flatten.map fun k => viol x (ofKey k)).sum := by
    simp [List.map_flatten, List.sum_flatten, Function.comp_def]
  have e2 := (keys_perm.map fun k => viol x (ofKey k)).sum_eq
  rw [e1, e2, numViolated_eq_sum, contextKeys]
  exact sum_viol_flatMap_rep x _ fun t ht => (bounds_of_mem ht).2.1

lemma eq_of_sum_eq {α : Type*} (k : ℕ) (L : List α) (f : α → ℕ) (h : ∀ a ∈ L, k ≤ f a)
    (hs : (L.map f).sum = k * L.length) : ∀ a ∈ L, f a = k := by
  induction L with
  | nil => intro a ha; cases ha
  | cons b L ih =>
    have hb := h b (List.mem_cons_self ..)
    have hL := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hlow := length_le_sum k L f hL
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at hs
    have h1 : f b = k := by omega
    have h2 : (L.map f).sum = k * L.length := by omega
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact h1
    · exact ih hL h2 a ha'

/-- An assignment with `315` violated contexts violates exactly three contexts of every doily of
the cover. -/
theorem doily_eq_three (x : ℕ → ZMod 2) (hx : numViolated 0 x = 315) {D : List ℕ}
    (hD : D ∈ doilies) : (D.map fun k => viol x (ofKey k)).sum = 3 := by
  have hs := sum_doilies x
  rw [hx] at hs
  refine eq_of_sum_eq 3 doilies (fun D => (D.map fun k => viol x (ofKey k)).sum)
    (fun D hD => three_le_doily x hD) ?_ D hD
  rw [hs, numDoilies_eq]
  rfl

/-- Conversely, an assignment that violates exactly three contexts of every doily of the cover
violates exactly `315` contexts. -/
theorem optimal_of_three (x : ℕ → ZMod 2)
    (h : ∀ D ∈ doilies, (D.map fun k => viol x (ofKey k)).sum = 3) : numViolated 0 x = 315 := by
  have hs := sum_doilies x
  have e : (doilies.map fun D => (D.map fun k => viol x (ofKey k)).sum) =
      doilies.map fun _ => 3 := List.map_congr_left h
  rw [e, List.map_const', List.sum_replicate, numDoilies_eq] at hs
  simp only [numDoilies, mult, smul_eq_mul] at hs
  omega

/-- The value of an assignment on the context at position `j` of a doily. -/
def violAt (x : ℕ → ZMod 2) (D : List ℕ) (j : ℕ) : Bool := decide (Violated x (ofKey (D.getD j 0)))

lemma sum_ite {α : Type*} (L : List α) (p : α → Bool) :
    (L.map fun a => if p a then 1 else 0).sum = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : p a
    · simp [h, ih]; omega
    · simp [h, ih]

/-- Every grid of every doily of the cover contains a violated context. -/
lemma one_le_grid (x : ℕ → ZMod 2) {D : List ℕ} (hD : D ∈ doilies) {G : List ℕ} (hG : G ∈ gridPos) :
    1 ≤ (G.filter (violAt x D)).length := by
  obtain ⟨i, hi, hD'⟩ := List.mem_flatMap.1 hD
  have hgrid := List.all_eq_true.1 (gridChk_all i hi) _ hD'
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hD'
  have hok := List.all_eq_true.1 hgrid G hG
  simp only [gridOK, Bool.and_eq_true, beq_iff_eq] at hok
  have hsign : ((G.map fun j => ofKey ((unpack n).getD j 0)).map
      fun t => negBit t.1 t.2).sum = 1 := by
    have := sum_map_b2 ((G.map fun j => ofKey ((unpack n).getD j 0)).map fun t => negB t.1 t.2)
    rw [hok.2, List.map_map] at this
    exact this
  have hS : ∀ t ∈ G.map (fun j => ofKey ((unpack n).getD j 0)),
      t.1 < 256 ∧ t.2 < 256 ∧ t.1 ^^^ t.2 < 256 := by
    intro t ht
    obtain ⟨j, hjG, rfl⟩ := List.mem_map.1 ht
    apply bounds_of_mem
    by_cases hj : j < (unpack n).length
    · exact mem_contexts_of_mem hD (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj)
    · have : (unpack n).length = 15 := by simp [unpack]
      rw [this] at hj
      have hG' : ∀ G ∈ gridPos, ∀ j ∈ G, j < 15 := by decide
      exact absurd (hG' G hG j hjG) hj
  obtain ⟨t, ht, hv⟩ := exists_violated_of_odd x _ hS hok.1 hsign
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
  have hmem : j ∈ G.filter (violAt x (unpack n)) :=
    List.mem_filter.2 ⟨hj, by simpa [violAt] using hv⟩
  exact List.length_pos_of_mem hmem

/-- Among fifteen lines of `GQ(2,2)`: if three are marked and every grid contains a marked line,
then one grid contains all three and each of the other nine contains exactly one. -/
lemma ruling_comb : ∀ L ∈ List.sublistsLen 3 (List.range 15),
    (∀ G ∈ gridPos, 1 ≤ (G.filter fun j => decide (j ∈ L)).length) →
    ∃ G ∈ gridPos, (G.filter fun j => decide (j ∈ L)).length = 3 ∧
      ∀ G' ∈ gridPos, G' ≠ G → (G'.filter fun j => decide (j ∈ L)).length = 1 := by
  decide +kernel

/-- **The violated contexts of an optimal assignment on a doily of the cover.** Exactly three
contexts of the doily are violated; one of its ten grids contains all three, and each of the other
nine grids contains exactly one of them. -/
theorem ruling_of_optimal (x : ℕ → ZMod 2) (hx : numViolated 0 x = 315) {D : List ℕ}
    (hD : D ∈ doilies) :
    ((List.range 15).filter (violAt x D)).length = 3 ∧
      ∃ G ∈ gridPos, (G.filter (violAt x D)).length = 3 ∧
        ∀ G' ∈ gridPos, G' ≠ G → (G'.filter (violAt x D)).length = 1 := by
  have h3 := doily_eq_three x hx hD
  have hlen : D.length = 15 := by
    obtain ⟨i, -, hD'⟩ := List.mem_flatMap.1 hD
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hD'
    simp [unpack]
  set v := violAt x D with hv
  have hcount : ((List.range 15).filter v).length = 3 := by
    rw [← sum_ite, ← h3]
    have e : D = (List.range 15).map fun j => D.getD j 0 := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j h1 h2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    conv_rhs => rw [e]
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    simp [hv, violAt, viol]
  set L := (List.range 15).filter v with hL
  have hmem : L ∈ List.sublistsLen 3 (List.range 15) :=
    List.mem_sublistsLen.2 ⟨List.filter_sublist, hcount⟩
  have hlt : ∀ G ∈ gridPos, ∀ j ∈ G, j < 15 := by decide
  have conv : ∀ G ∈ gridPos, (G.filter fun j => decide (j ∈ L)) = G.filter v := by
    intro G hG
    refine List.filter_congr fun j hj => ?_
    have hj15 := hlt G hG j hj
    rw [hL]
    by_cases h : v j = true
    · simp [List.mem_filter, h, hj15]
    · simp [List.mem_filter, h]
  obtain ⟨G, hG, hG3, hrest⟩ := ruling_comb L hmem
    (fun G hG => by rw [conv G hG]; exact one_le_grid x hD hG)
  refine ⟨hcount, G, hG, by rw [← conv G hG]; exact hG3, fun G' hG' hne => ?_⟩
  rw [← conv G' hG']
  exact hrest G' hG' hne

end Contextuality.Pauli.Q8Plus
