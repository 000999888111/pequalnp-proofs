import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.ComparatorBank

namespace PEqualNP.Outside.L_meta_95801_aux

open PEqualNP.ComparatorBank

def cnt {n : ℕ} (v : Fin n → Bool) : ℕ := (Finset.univ.filter (fun l => v l = true)).card

theorem countP_eq_card {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter (fun j => p j = true)).card := by
  rw [Finset.card_filter, Fin.sum_univ_def, List.countP_eq_length_filter]
  induction (List.finRange n) with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true <;> simp [h, ih] <;> omega

theorem sum_split {n : ℕ} (f : Fin n → ℕ) (a b : Fin n) (h : a ≠ b) :
    ∑ l, f l = f a + f b + ∑ l ∈ (Finset.univ.erase a).erase b, f l := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ b⟩), add_assoc]

theorem cnt_applyComp {n : ℕ} (v : Fin n → Bool) (c : Fin n × Fin n) :
    cnt (applyComp v c) = cnt v := by
  by_cases h : c.1 = c.2
  · have : applyComp v c = v := by
      funext l
      unfold applyComp
      by_cases h1 : l = c.1
      · subst h1; rw [if_pos rfl, ← h]; simp
      · rw [if_neg h1]
        by_cases h2 : l = c.2
        · subst h2; exact absurd h (Ne.symm h1)
        · rw [if_neg h2]
    rw [this]
  · unfold cnt
    rw [Finset.card_filter, Finset.card_filter, sum_split _ c.1 c.2 h, sum_split _ c.1 c.2 h]
    have hrest : ∑ l ∈ (Finset.univ.erase c.1).erase c.2,
        (if applyComp v c l = true then 1 else 0) =
        ∑ l ∈ (Finset.univ.erase c.1).erase c.2, (if v l = true then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro l hl
      simp only [Finset.mem_erase] at hl
      unfold applyComp
      rw [if_neg hl.2.1, if_neg hl.1]
    rw [hrest]
    unfold applyComp
    rw [if_pos rfl, if_neg (Ne.symm h), if_pos rfl]
    cases v c.1 <;> cases v c.2 <;> simp

theorem cnt_run {n : ℕ} (N : Network n) (x : Fin n → Bool) : cnt (run N x) = cnt x := by
  unfold run
  induction N generalizing x with
  | nil => rfl
  | cons c N ih => rw [List.foldl_cons, ih, cnt_applyComp]

theorem sorted_lane {n : ℕ} (y : Fin n → Bool) (hy : ∀ a b : Fin n, a ≤ b → y a ≤ y b)
    (l : Fin n) : y l = decide (n - l.val ≤ cnt y) := by
  unfold cnt
  cases hl : y l
  · have hsub : Finset.univ.filter (fun l' => y l' = true) ⊆ Finset.Ioi l := by
      intro l' hl'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
      rw [Finset.mem_Ioi]
      by_contra hc
      have := hy l' l (not_lt.1 hc)
      rw [hl', hl] at this
      exact absurd this (by decide)
    have := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at this
    have := l.isLt
    symm
    rw [decide_eq_false_iff_not]
    omega
  · have hsub : Finset.Ici l ⊆ Finset.univ.filter (fun l' => y l' = true) := by
      intro l' hl'
      rw [Finset.mem_Ici] at hl'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hy l l' hl'
      rw [hl] at this
      cases h : y l'
      · rw [h] at this; exact absurd this (by decide)
      · rfl
    have := Finset.card_le_card hsub
    rw [Fin.card_Ici] at this
    symm
    rw [decide_eq_true_iff]
    omega

theorem del_eq {n : ℕ} (i : Fin n) (k : ℕ) (x : Fin n → Bool) :
    del i k x = (decide (k + 1 ≤ cnt x) || (decide (k ≤ cnt x) && !x i)) := by
  unfold del
  rw [countP_eq_card]
  have hf : Finset.univ.filter (fun j => (decide (j ≠ i) && x j) = true) =
      (Finset.univ.filter (fun j => x j = true)).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Bool.and_eq_true,
      decide_eq_true_eq]
  rw [hf]
  unfold cnt
  cases hx : x i
  · have : i ∉ Finset.univ.filter (fun j => x j = true) := by simp [hx]
    rw [Finset.erase_eq_of_notMem this]
    cases h1 : decide (k + 1 ≤ (Finset.univ.filter (fun j => x j = true)).card) <;>
      cases h2 : decide (k ≤ (Finset.univ.filter (fun j => x j = true)).card) <;> simp_all <;> omega
  · have hm : i ∈ Finset.univ.filter (fun j => x j = true) := by simp [hx]
    have := Finset.card_erase_add_one hm
    cases h1 : decide (k + 1 ≤ (Finset.univ.filter (fun j => x j = true)).card) <;>
      simp_all <;> omega

theorem flatMap_two {α β : Type} (L : List α) (g : α → List β) (hg : ∀ a, (g a).length = 2)
    (t j : ℕ) (ht : t < L.length) (hj : j < 2) :
    (L.flatMap g)[2 * t + j]? = (g L[t])[j]? := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a L ih =>
    rw [List.flatMap_cons]
    cases t with
    | zero =>
      rw [List.getElem?_append_left (by rw [hg]; omega)]
      simp
    | succ s =>
      rw [List.getElem?_append_right (by rw [hg]; omega), hg]
      have := ih s (by simp at ht; omega)
      rw [show 2 * (s + 1) + j - 2 = 2 * s + j by omega, this]
      simp

theorem bank_raw {n : ℕ} (N : Network n) (l : Fin n) :
    (bank N)[l.val]? = some (fun x => x l) := by
  unfold bank
  rw [List.getElem?_append_left (by simp)]
  simp

theorem bank_comp {n : ℕ} (N : Network n) (t j : ℕ) (ht : t < N.length) (hj : j < 2) :
    (bank N)[n + (2 * t + j)]? = (compOut N t N[t])[j]? := by
  unfold bank
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
  rw [flatMap_two _ _ (fun a => by simp [compOut]) t j (by simpa using ht) hj]
  simp

theorem lane_in_bank {n : ℕ} (N : Network n) :
    ∀ t ≤ N.length, ∀ l : Fin n, ∃ w : ℕ, ∃ f : (Fin n → Bool) → Bool, (bank N)[w]? = some f ∧
      ∀ x, f x = run (N.take t) x l := by
  intro t
  induction t with
  | zero =>
    intro _ l
    exact ⟨l.val, _, bank_raw N l, fun x => by simp [run]⟩
  | succ t ih =>
    intro ht l
    have hrun : ∀ x, run (N.take (t + 1)) x = applyComp (run (N.take t) x) N[t] := by
      intro x
      unfold run
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append]
      rfl
    by_cases h1 : l = N[t].1
    · refine ⟨n + (2 * t + 0), _, bank_comp N t 0 (by omega) (by omega), fun x => ?_⟩
      rw [hrun]
      unfold applyComp
      rw [if_pos h1]
    · by_cases h2 : l = N[t].2
      · refine ⟨n + (2 * t + 1), _, bank_comp N t 1 (by omega) (by omega), fun x => ?_⟩
        rw [hrun]
        unfold applyComp
        rw [if_neg h1, if_pos h2]
      · obtain ⟨w, f, hw, hf⟩ := ih (by omega) l
        refine ⟨w, f, hw, fun x => ?_⟩
        rw [hrun, hf]
        unfold applyComp
        rw [if_neg h1, if_neg h2]

theorem foldl_app (gs : List Gate) (init : List Bool) :
    ∃ r, gs.foldl (fun vals g => vals ++ [gateVal vals g]) init = init ++ r := by
  induction gs generalizing init with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (init ++ [gateVal init g])
    exact ⟨[gateVal init g] ++ r, by rw [List.foldl_cons, hr, List.append_assoc]⟩

theorem foldl_len (gs : List Gate) (init : List Bool) :
    (gs.foldl (fun vals g => vals ++ [gateVal vals g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp; omega

theorem eval_base {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (x : Fin n → Bool) (w : ℕ) (f : (Fin n → Bool) → Bool) (hw : B[w]? = some f) :
    evalWire B gs x w = f x := by
  have hlt : w < B.length := by
    rcases Nat.lt_or_ge w B.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hw; cases hw
  unfold evalWire wireVals
  obtain ⟨r, hr⟩ := foldl_app gs (B.map (fun f => f x))
  rw [hr, List.getD_append _ _ _ _ (by simpa using hlt), List.getD_eq_getElem?_getD,
    List.getElem?_map, hw]
  rfl

theorem eval_gate {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (x : Fin n → Bool) (k : ℕ) (hk : k < gs.length) (ha : gs[k].a < B.length + k)
    (hb : gs[k].b < B.length + k) :
    evalWire B gs x (B.length + k) = gateVal (wireVals B gs x) gs[k] := by
  set V0 := wireVals B (gs.take k) x with hV0
  have hlen : V0.length = B.length + k := by
    rw [hV0]; unfold wireVals; rw [foldl_len]; simp; omega
  have hsplit : wireVals B gs x =
      (gs.drop (k + 1)).foldl (fun vals g => vals ++ [gateVal vals g]) (V0 ++ [gateVal V0 gs[k]]) := by
    conv_lhs => rw [← List.take_append_drop k gs, List.drop_eq_getElem_cons hk]
    unfold wireVals
    rw [List.foldl_append, List.foldl_cons]
    rfl
  obtain ⟨r, hr⟩ := foldl_app (gs.drop (k + 1)) (V0 ++ [gateVal V0 gs[k]])
  have hW : wireVals B gs x = V0 ++ ([gateVal V0 gs[k]] ++ r) := by
    rw [hsplit, hr, List.append_assoc]
  have hg : gateVal (wireVals B gs x) gs[k] = gateVal V0 gs[k] := by
    rw [hW]
    unfold gateVal
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  unfold evalWire
  rw [hg, hW, ← hlen, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  rfl

end PEqualNP.Outside.L_meta_95801_aux

open PEqualNP.ComparatorBank PEqualNP.Outside.L_meta_95801_aux

theorem PEqualNP.Outside.L_meta_95801 : (∀ (n : Nat) (N : PEqualNP.ComparatorBank.Network n), PEqualNP.ComparatorBank.Sorts N →
  ∀ i : Fin n,
    ∃ gates : List PEqualNP.ComparatorBank.Gate,
      PEqualNP.ComparatorBank.WellFormed (PEqualNP.ComparatorBank.bank N) gates ∧ gates.length ≤ 2 * n - 1 ∧ PEqualNP.ComparatorBank.notCount gates ≤ 1 ∧
      PEqualNP.ComparatorBank.ComputesAll (PEqualNP.ComparatorBank.bank N) gates ((List.range (n - 1)).map (fun t => PEqualNP.ComparatorBank.del i (t + 1)))) := by
  intro n N hS i
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hMn : n ≤ (bank N).length := by simp [bank]
  have hrunN : ∀ x (l : Fin n), run N x l = decide (n - l.val ≤ cnt x) := fun x l => by
    rw [sorted_lane (run N x) (hS x) l, cnt_run]
  have hlane : ∀ l : Fin n, ∃ w, w < (bank N).length ∧
      ∀ gs x, evalWire (bank N) gs x w = decide (n - l.val ≤ cnt x) := by
    intro l
    obtain ⟨w, f, hw, hf⟩ := lane_in_bank N N.length le_rfl l
    refine ⟨w, ?_, fun gs x => ?_⟩
    · rcases Nat.lt_or_ge w (bank N).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hw; cases hw
    · rw [eval_base _ gs x w f hw, hf, List.take_length, hrunN]
  choose W hWlt hW using hlane
  obtain ⟨Wn, hWnlt, hWnv⟩ : ∃ Wn : ℕ → ℕ, (∀ l, Wn l < (bank N).length) ∧
      ∀ l, l < n → ∀ gs x, evalWire (bank N) gs x (Wn l) = decide (n - l ≤ cnt x) := by
    refine ⟨fun l => if h : l < n then W ⟨l, h⟩ else 0, fun l => ?_, fun l h gs x => ?_⟩
    · dsimp only
      by_cases h : l < n
      · rw [dif_pos h]; exact hWlt _
      · rw [dif_neg h]; omega
    · dsimp only
      rw [dif_pos h]; exact hW ⟨l, h⟩ gs x
  obtain ⟨gateAt, hgA⟩ : ∃ g : ℕ → Gate, ∀ k, g k =
      if k = 0 then ⟨Op.not, i.val, 0⟩ else if k % 2 = 1 then
        ⟨Op.and, Wn (n - 1 - (k - 1) / 2), (bank N).length⟩
      else ⟨Op.or, Wn (n - 2 - (k - 2) / 2), (bank N).length + k - 1⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨gs, hgs⟩ : ∃ gs, gs = (List.range (2 * n - 1)).map gateAt := ⟨_, rfl⟩
  have hlen : gs.length = 2 * n - 1 := by simp [hgs]
  have hget : ∀ k (h : k < gs.length), gs[k] = gateAt k := by
    intro k h; simp [hgs]
  have hab : ∀ k (h : k < gs.length), gs[k].a < (bank N).length + k ∧
      gs[k].b < (bank N).length + k := by
    intro k h
    rw [hget k h, hgA k]
    have := hWnlt (n - 1 - (k - 1) / 2)
    have := hWnlt (n - 2 - (k - 2) / 2)
    have := i.isLt
    split_ifs with h0 h1
    · simp only []; omega
    · simp only []; omega
    · simp only []; omega
  have hwf : WellFormed (bank N) gs := fun g => hab g.val g.isLt
  have hNOT : ∀ x, evalWire (bank N) gs x ((bank N).length + 0) = !x i := by
    intro x
    have h0 : 0 < gs.length := by omega
    rw [eval_gate _ gs x 0 h0 (hab 0 h0).1 (hab 0 h0).2, hget 0 h0, hgA 0, if_pos rfl]
    have := eval_base (bank N) gs x i.val _ (bank_raw N i)
    unfold evalWire at this
    unfold gateVal
    simp only []
    rw [this]
  have hAND : ∀ j, j < n - 1 → ∀ x, evalWire (bank N) gs x ((bank N).length + (1 + 2 * j)) =
      (decide (j + 1 ≤ cnt x) && !x i) := by
    intro j hj x
    have hk : 1 + 2 * j < gs.length := by omega
    have e1 : 1 + 2 * j ≠ 0 := by omega
    have e2 : (1 + 2 * j) % 2 = 1 := by omega
    have e3 : (1 + 2 * j - 1) / 2 = j := by omega
    rw [eval_gate _ gs x _ hk (hab _ hk).1 (hab _ hk).2, hget _ hk, hgA, if_neg e1, if_pos e2, e3]
    unfold gateVal
    simp only []
    change (evalWire (bank N) gs x (Wn (n - 1 - j)) && evalWire (bank N) gs x (bank N).length) = _
    rw [hWnv _ (by omega), ← Nat.add_zero (bank N).length, hNOT,
      show n - (n - 1 - j) = j + 1 by omega]
  have hOR : ∀ t, t < n - 1 → ∀ x, evalWire (bank N) gs x ((bank N).length + (2 + 2 * t)) =
      del i (t + 1) x := by
    intro t ht x
    have hk : 2 + 2 * t < gs.length := by omega
    have e1 : 2 + 2 * t ≠ 0 := by omega
    have e2 : ¬ (2 + 2 * t) % 2 = 1 := by omega
    have e3 : (2 + 2 * t - 2) / 2 = t := by omega
    have e4 : (bank N).length + (2 + 2 * t) - 1 = (bank N).length + (1 + 2 * t) := by omega
    rw [eval_gate _ gs x _ hk (hab _ hk).1 (hab _ hk).2, hget _ hk, hgA, if_neg e1, if_neg e2, e3,
      e4]
    unfold gateVal
    simp only []
    change (evalWire (bank N) gs x (Wn (n - 2 - t)) ||
      evalWire (bank N) gs x ((bank N).length + (1 + 2 * t))) = _
    rw [hWnv _ (by omega), hAND t ht, show n - (n - 2 - t) = t + 1 + 1 by omega, del_eq]
  refine ⟨gs, hwf, by omega, ?_, ?_⟩
  · unfold notCount
    rw [hgs, show 2 * n - 1 = (2 * n - 2) + 1 by omega, List.range_succ_eq_map, List.map_cons,
      List.countP_cons, List.map_map, List.countP_eq_zero.2]
    · rw [hgA 0, if_pos rfl]; simp
    · intro g hg
      rw [List.mem_map] at hg
      obtain ⟨k, _, rfl⟩ := hg
      simp only [Function.comp, hgA, Nat.succ_ne_zero, ite_false]
      split_ifs <;> simp
  · intro f hf
    rw [List.mem_map] at hf
    obtain ⟨t, ht, rfl⟩ := hf
    rw [List.mem_range] at ht
    exact ⟨(bank N).length + (2 + 2 * t), by omega, fun x => hOR t ht x⟩
