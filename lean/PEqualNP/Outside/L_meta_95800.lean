import PEqualNP.Defs
import PEqualNP.Defs.ComparatorBank

namespace PEqualNP.Outside.L_meta_95800
open PEqualNP.ComparatorBank

def cnt {n : Nat} (v : Fin n → Bool) : Nat := ∑ l, (if v l then 1 else 0)

theorem cnt_apply {n : Nat} (v : Fin n → Bool) (c : Fin n × Fin n) :
    cnt (applyComp v c) = cnt v := by
  obtain ⟨a, b⟩ := c
  by_cases hab : a = b
  · subst hab
    unfold cnt
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold applyComp
    by_cases hl : l = a
    · subst hl; simp
    · simp [hl]
  · unfold cnt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hb : b ∈ (Finset.univ.erase a) := by simp [Ne.symm hab]
    rw [← Finset.add_sum_erase _ _ hb, ← Finset.add_sum_erase _ _ hb]
    have hrest : ∑ l ∈ (Finset.univ.erase a).erase b, (if applyComp v (a, b) l then 1 else 0)
        = ∑ l ∈ (Finset.univ.erase a).erase b, (if v l then 1 else 0) := by
      refine Finset.sum_congr rfl (fun l hl => ?_)
      simp only [Finset.mem_erase] at hl
      simp [applyComp, hl.1, hl.2.1]
    rw [hrest]
    simp only [applyComp, if_neg (Ne.symm hab)]
    cases v a <;> cases v b <;> simp

theorem cnt_run {n : Nat} (N : Network n) (x : Fin n → Bool) : cnt (run N x) = cnt x := by
  unfold run
  induction N generalizing x with
  | nil => rfl
  | cons c N ih => simp only [List.foldl_cons]; rw [ih, cnt_apply]

theorem sorted_lane {n : Nat} (w : Fin n → Bool) (hw : ∀ a b : Fin n, a ≤ b → w a ≤ w b)
    (l : Fin n) : w l = decide (n ≤ l.val + cnt w) := by
  have hc : cnt w = (Finset.univ.filter (fun j => w j = true)).card := by
    unfold cnt; rw [Finset.card_filter]
  cases h : w l
  · symm; rw [decide_eq_false_iff_not]; intro hle
    have hsub : Finset.univ.filter (fun j => w j = true) ⊆ Finset.Ioi l := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Ioi]
      by_contra hjl
      have := hw j l (not_lt.mp hjl)
      rw [hj, h] at this; exact absurd this (by decide)
    have := Finset.card_le_card hsub
    rw [Fin.card_Ioi, ← hc] at this
    omega
  · symm; rw [decide_eq_true_iff]
    have hsub : Finset.Ici l ⊆ Finset.univ.filter (fun j => w j = true) := by
      intro j hj
      simp only [Finset.mem_Ici] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hw l j hj
      rw [h] at this
      revert this; cases w j <;> decide
    have := Finset.card_le_card hsub
    rw [Fin.card_Ici, ← hc] at this
    omega

theorem del_eq {n : Nat} (i : Fin n) (k : Nat) (x : Fin n → Bool) :
    del i k x = ((decide (k ≤ cnt x) && !x i) || decide (k + 1 ≤ cnt x)) := by
  have h1 : (List.finRange n).countP (fun j => decide (j ≠ i) && x j) + (if x i then 1 else 0)
      = cnt x := by
    unfold cnt
    have hl : (List.finRange n).countP (fun j => decide (j ≠ i) && x j)
        = ∑ l, (if (decide (l ≠ i) && x l) = true then 1 else 0) := by
      rw [← Finset.card_filter, List.countP_eq_length_filter]
      rw [Finset.card_def, Finset.filter_val, Fin.univ_def]
      rw [Multiset.filter_coe, Multiset.coe_card]
      simp
    rw [hl, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hr : ∑ l ∈ Finset.univ.erase i, (if (decide (l ≠ i) && x l) = true then 1 else 0)
        = ∑ l ∈ Finset.univ.erase i, (if x l then 1 else 0) := by
      refine Finset.sum_congr rfl (fun l hl => ?_)
      simp only [Finset.mem_erase] at hl
      simp [hl.1]
    rw [hr]; simp; omega
  unfold del
  cases hx : x i <;> simp [hx] at h1 ⊢
  · rw [h1]; apply Bool.eq_iff_iff.mpr; simp; omega
  · rw [← h1]; omega

theorem lane_in_bank {n : Nat} (N : Network n) :
    ∀ t, t ≤ N.length → ∀ l : Fin n, ∃ f ∈ bank N, ∀ x, f x = run (N.take t) x l := by
  intro t
  induction t with
  | zero =>
    intro _ l
    refine ⟨fun x => x l, ?_, fun x => rfl⟩
    unfold bank
    exact List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)
  | succ t ih =>
    intro ht l
    have htl : t < N.length := ht
    have hrun : ∀ x, run (N.take (t+1)) x = applyComp (run (N.take t) x) N[t] := by
      intro x
      unfold run
      rw [List.take_succ_eq_append_getElem htl, List.foldl_append]; rfl
    have hmem : ∀ f ∈ compOut N t N[t], f ∈ bank N := by
      intro f hf
      unfold bank
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨t, htl⟩, List.mem_finRange _, hf⟩)
    by_cases h1 : l = N[t].1
    · refine ⟨_, hmem _ (List.mem_cons_self ..), fun x => ?_⟩
      rw [hrun]; simp [applyComp, h1]
    · by_cases h2 : l = N[t].2
      · refine ⟨_, hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun x => ?_⟩
        rw [hrun]; simp only [applyComp, if_neg h1]; rw [if_pos h2]
      · obtain ⟨f, hf, hfx⟩ := ih (by omega) l
        refine ⟨f, hf, fun x => ?_⟩
        rw [hrun, hfx]; simp [applyComp, h1, h2]

theorem lane_idx {n : Nat} (N : Network n) (t : Nat) (ht : t ≤ N.length) (l : Fin n) :
    ∃ w, ∃ h : w < (bank N).length, ∀ x, (bank N)[w] x = run (N.take t) x l := by
  obtain ⟨f, hf, hfx⟩ := lane_in_bank N t ht l
  obtain ⟨w, hw, he⟩ := List.mem_iff_getElem.mp hf
  exact ⟨w, hw, fun x => by rw [he, hfx]⟩

theorem main (n : Nat) (N : Network n) (hs : Sorts N) (i : Fin n) (k : Nat)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    ∃ gates : List Gate,
      WellFormed (bank N) gates ∧ gates.length ≤ 3 ∧ notCount gates ≤ 1 ∧
      Computes (bank N) gates (del i k) := by
  obtain ⟨wi, hwi, hi⟩ := lane_idx N 0 (Nat.zero_le _) i
  obtain ⟨wa, hwa, ha⟩ := lane_idx N N.length le_rfl ⟨n - k, by omega⟩
  obtain ⟨wb, hwb, hb⟩ := lane_idx N N.length le_rfl ⟨n - k - 1, by omega⟩
  rw [List.take_length] at ha hb
  have hc := cnt_run N
  have hsa := fun x => sorted_lane (run N x) (hs x) ⟨n - k, by omega⟩
  have hsb := fun x => sorted_lane (run N x) (hs x) ⟨n - k - 1, by omega⟩
  refine ⟨[⟨Op.not, wi, wi⟩, ⟨Op.and, wa, (bank N).length⟩, ⟨Op.or, (bank N).length + 1, wb⟩],
    ?_, by simp, ?_, ?_⟩
  · intro g
    fin_cases g <;> simp <;> omega
  · simp [notCount]
  · refine ⟨(bank N).length + 2, by simp, fun x => ?_⟩
    simp [evalWire, wireVals, gateVal, List.getD_eq_getElem?_getD, List.getElem?_append, hwi, hwa, hwb]
    rw [hi, ha, hb, hsa, hsb, hc, del_eq]
    simp [run]
    have e1 : (n ≤ n - k + cnt x) ↔ (k ≤ cnt x) := by omega
    have e2 : (n ≤ n - k - 1 + cnt x) ↔ (k < cnt x) := by omega
    simp only [e1, e2]

end PEqualNP.Outside.L_meta_95800

theorem PEqualNP.Outside.L_meta_95800 : ∀ (n : Nat) (N : PEqualNP.ComparatorBank.Network n), PEqualNP.ComparatorBank.Sorts N →
  ∀ (i : Fin n) (k : Nat), 1 ≤ k → k ≤ n - 1 →
    ∃ gates : List PEqualNP.ComparatorBank.Gate,
      PEqualNP.ComparatorBank.WellFormed (PEqualNP.ComparatorBank.bank N) gates ∧ gates.length ≤ 3 ∧ PEqualNP.ComparatorBank.notCount gates ≤ 1 ∧
      PEqualNP.ComparatorBank.Computes (PEqualNP.ComparatorBank.bank N) gates (PEqualNP.ComparatorBank.del i k) :=
  fun n N hs i k hk1 hk2 => PEqualNP.Outside.L_meta_95800.main n N hs i k hk1 hk2
