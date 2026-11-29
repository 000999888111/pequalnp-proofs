import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2139_aux

section Setup

variable {m a : Nat}

def pastC (c : Fin m → Fin a → Nat) (x : Fin m → Fin a) : Nat :=
  Finset.univ.sum (fun i : Fin m => Finset.univ.sum (c i) - c i (x i))

def gapC (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a) (i : Fin m) : Nat :=
  c i (top i) - c i (runner i)

lemma pastC_diff_le (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a)
    (htop : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i))
    (x : Fin m → Fin a) :
    pastC c top + ∑ i : Fin m, (if x i ≠ top i then gapC c top runner i else 0) ≤ pastC c x := by
  unfold pastC gapC
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hle_sum : c i (top i) ≤ Finset.univ.sum (c i) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (top i))
  have hle_top : c i (x i) ≤ c i (top i) := (htop i).2.1 (x i)
  by_cases hx : x i = top i
  · simp [hx]
  · simp only [hx, ne_eq, not_false_eq_true, ite_true]
    have hle_run : c i (x i) ≤ c i (runner i) := (htop i).2.2 (x i) hx
    have hrun_top : c i (runner i) ≤ c i (top i) := (htop i).2.1 (runner i)
    omega

lemma pastC_update_runner (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a)
    (htop : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i))
    (u : Fin m) :
    pastC c (Function.update top u (runner u)) = pastC c top + gapC c top runner u := by
  unfold pastC gapC
  have hsplit : ∀ f : Fin m → Nat, Finset.univ.sum f = f u + (Finset.univ.erase u).sum f :=
    fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)).symm
  rw [hsplit, hsplit (fun i => Finset.univ.sum (c i) - c i (top i))]
  have hrest : (Finset.univ.erase u).sum (fun i => Finset.univ.sum (c i) - c i (Function.update top u (runner u) i)) =
      (Finset.univ.erase u).sum (fun i => Finset.univ.sum (c i) - c i (top i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ u := Finset.ne_of_mem_erase hi
    rw [Function.update_of_ne hne]
  rw [hrest, Function.update_self]
  have hle_sum : c u (top u) ≤ Finset.univ.sum (c u) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (top u))
  have hrun_top : c u (runner u) ≤ c u (top u) := (htop u).2.1 (runner u)
  omega

lemma pastC_ge_top (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a)
    (htop : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i))
    (x : Fin m → Fin a) :
    pastC c top ≤ pastC c x := by
  have h := pastC_diff_le c top runner htop x
  omega

lemma eq_top_of_gt_E (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a)
    (htop : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i))
    {e : Nat} (he : pastC c top ≤ e) {x : Fin m → Fin a} (hx : pastC c x ≤ e)
    {i : Fin m} (hi : e - pastC c top < gapC c top runner i) :
    x i = top i := by
  by_contra hne
  have hdiff := pastC_diff_le c top runner htop x
  have hsing : gapC c top runner i ≤ ∑ k : Fin m, (if x k ≠ top k then gapC c top runner k else 0) := by
    have hle := Finset.single_le_sum (f := fun k => if x k ≠ top k then gapC c top runner k else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [hne, ne_eq, not_false_eq_true, ite_true] at hle
    exact hle
  omega

lemma pastC_two_words (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a)
    (htop : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i))
    (u1 u2 : Fin m) (hu12 : u1 ≠ u2) (x y : Fin m → Fin a) :
    (x u1 ≠ y u1 → pastC c top + pastC c top + gapC c top runner u1 ≤ pastC c x + pastC c y) ∧
    (x u1 ≠ y u1 → x u2 ≠ y u2 →
      pastC c top + pastC c top + gapC c top runner u1 + gapC c top runner u2 ≤ pastC c x + pastC c y) := by
  have hx := pastC_diff_le c top runner htop x
  have hy := pastC_diff_le c top runner htop y
  have hterm : ∀ (w : Fin m → Fin a) (u : Fin m), w u ≠ top u →
      gapC c top runner u ≤
        ∑ k : Fin m, (if w k ≠ top k then gapC c top runner k else 0) := by
    intro w u hne
    have hle := Finset.single_le_sum (f := fun k => if w k ≠ top k then gapC c top runner k else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have hite : (if w u ≠ top u then gapC c top runner u else 0) = gapC c top runner u := by
      simp [hne]
    rwa [hite] at hle
  have htwo : ∀ (w : Fin m → Fin a), w u1 ≠ top u1 → w u2 ≠ top u2 →
      gapC c top runner u1 + gapC c top runner u2 ≤
        ∑ k : Fin m, (if w k ≠ top k then gapC c top runner k else 0) := by
    intro w h1 h2
    have hsub : ({u1, u2} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun k => if w k ≠ top k then gapC c top runner k else 0) hsub
    rw [Finset.sum_pair hu12] at hle
    have hite1 : (if w u1 ≠ top u1 then gapC c top runner u1 else 0) = gapC c top runner u1 := by
      simp [h1]
    have hite2 : (if w u2 ≠ top u2 then gapC c top runner u2 else 0) = gapC c top runner u2 := by
      simp [h2]
    rwa [hite1, hite2] at hle
  constructor
  · intro h1
    by_cases hx1 : x u1 = top u1
    · have hy1 : y u1 ≠ top u1 := fun h => h1 (hx1.trans h.symm)
      have := hterm y u1 hy1
      omega
    · have := hterm x u1 hx1
      omega
  · intro h1 h2
    by_cases hx1 : x u1 = top u1 <;> by_cases hx2 : x u2 = top u2
    · have hy1 : y u1 ≠ top u1 := fun h => h1 (hx1.trans h.symm)
      have hy2 : y u2 ≠ top u2 := fun h => h2 (hx2.trans h.symm)
      have := htwo y hy1 hy2
      omega
    · have hy1 : y u1 ≠ top u1 := fun h => h1 (hx1.trans h.symm)
      have := hterm x u2 hx2
      have := hterm y u1 hy1
      omega
    · have hy2 : y u2 ≠ top u2 := fun h => h2 (hx2.trans h.symm)
      have := hterm x u1 hx1
      have := hterm y u2 hy2
      omega
    · have := htwo x hx1 hx2
      omega

end Setup

lemma rank_split {cap : Nat} (S : Finset (Fin cap)) (a b : Nat) :
    let rank := fun k : Fin cap => (S.filter (fun h => h.val < k.val)).card
    (S.filter (fun k => rank k < a)).card = min S.card a ∧
    (S.filter (fun k => a ≤ rank k ∧ rank k < a + b)).card = min (S.card - a) b ∧
    (S.filter (fun k => a + b ≤ rank k)).card = S.card - (a + b) := by
  intro rank
  have hbij : Set.BijOn rank (S : Set (Fin cap)) (Finset.range S.card : Set Nat) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_coe] at hk ⊢
      rw [Finset.mem_range]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : k ∈ S.filter (fun h => h.val < k.val) := heq.symm ▸ hk
      have hlt := (Finset.mem_filter.mp hmem).2
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_coe] at hk1 hk2
      by_contra hne
      have hval : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
      · have hsub : S.filter (fun h => h.val < k1.val) ⊂ S.filter (fun h => h.val < k2.val) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun h hh => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, by have := (Finset.mem_filter.mp hh).2; omega⟩, ?_⟩
          intro hfeq
          have hm : k1 ∈ S.filter (fun h => h.val < k2.val) := Finset.mem_filter.mpr ⟨hk1, hlt⟩
          rw [← hfeq] at hm
          have := (Finset.mem_filter.mp hm).2
          omega
        have := Finset.card_lt_card hsub
        dsimp only [rank] at heq
        omega
      · have hsub : S.filter (fun h => h.val < k2.val) ⊂ S.filter (fun h => h.val < k1.val) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun h hh => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, by have := (Finset.mem_filter.mp hh).2; omega⟩, ?_⟩
          intro hfeq
          have hm : k2 ∈ S.filter (fun h => h.val < k1.val) := Finset.mem_filter.mpr ⟨hk2, hgt⟩
          rw [← hfeq] at hm
          have := (Finset.mem_filter.mp hm).2
          omega
        have := Finset.card_lt_card hsub
        dsimp only [rank] at heq
        omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      have hne : (S.image rank) = Finset.range S.card := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
          rw [Finset.mem_range]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          have hm : k ∈ S.filter (fun h => h.val < k.val) := heq.symm ▸ hk
          have := (Finset.mem_filter.mp hm).2
          omega
        · rw [Finset.card_range, Finset.card_image_of_injOn]
          intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_coe] at hk1 hk2
          by_contra hne
          have hval : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
          · have hsub : S.filter (fun h => h.val < k1.val) ⊂ S.filter (fun h => h.val < k2.val) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun h hh => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, by have := (Finset.mem_filter.mp hh).2; omega⟩, ?_⟩
              intro hfeq
              have hm : k1 ∈ S.filter (fun h => h.val < k2.val) := Finset.mem_filter.mpr ⟨hk1, hlt⟩
              rw [← hfeq] at hm; have := (Finset.mem_filter.mp hm).2; omega
            have := Finset.card_lt_card hsub; dsimp only [rank] at heq; omega
          · have hsub : S.filter (fun h => h.val < k2.val) ⊂ S.filter (fun h => h.val < k1.val) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun h hh => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, by have := (Finset.mem_filter.mp hh).2; omega⟩, ?_⟩
              intro hfeq
              have hm : k2 ∈ S.filter (fun h => h.val < k1.val) := Finset.mem_filter.mpr ⟨hk2, hgt⟩
              rw [← hfeq] at hm; have := (Finset.mem_filter.mp hm).2; omega
            have := Finset.card_lt_card hsub; dsimp only [rank] at heq; omega
      have hmem : r ∈ S.image rank := hne.symm ▸ Finset.mem_range.mpr hr
      obtain ⟨k, hk, hrk⟩ := Finset.mem_image.mp hmem
      exact ⟨k, hk, hrk⟩
  have hfilt : ∀ (P : Nat → Prop) [DecidablePred P],
      (S.filter (fun k => P (rank k))).card = ((Finset.range S.card).filter P).card := by
    intro P _
    apply Finset.card_bij (fun k _ => rank k)
    · intro k hk
      obtain ⟨hkS, hPk⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hbij.mapsTo hkS, hPk⟩
    · intro k1 hk1 k2 hk2 heq
      exact hbij.injOn (Finset.mem_filter.mp hk1).1 (Finset.mem_filter.mp hk2).1 heq
    · intro r hr
      obtain ⟨hrR, hPr⟩ := Finset.mem_filter.mp hr
      obtain ⟨k, hkS, hrk⟩ := hbij.surjOn hrR
      exact ⟨k, Finset.mem_filter.mpr ⟨hkS, hrk.symm ▸ hPr⟩, hrk⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hfilt (fun r => r < a)]
    have heq : (Finset.range S.card).filter (fun r => r < a) = Finset.range (min S.card a) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [heq, Finset.card_range]
  · rw [hfilt (fun r => a ≤ r ∧ r < a + b)]
    have hdisj : Disjoint ((Finset.range S.card).filter (fun r => r < a))
        ((Finset.range S.card).filter (fun r => a ≤ r ∧ r < a + b)) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : (Finset.range S.card).filter (fun r => r < a) ∪
        (Finset.range S.card).filter (fun r => a ≤ r ∧ r < a + b) =
        Finset.range (min S.card (a + b)) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_range] at hc
    have h1 : ((Finset.range S.card).filter (fun r => r < a)).card = min S.card a := by
      have heq : (Finset.range S.card).filter (fun r => r < a) = Finset.range (min S.card a) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [heq, Finset.card_range]
    omega
  · rw [hfilt (fun r => a + b ≤ r)]
    have hdisj : Disjoint ((Finset.range S.card).filter (fun r => r < a + b))
        ((Finset.range S.card).filter (fun r => a + b ≤ r)) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : (Finset.range S.card).filter (fun r => r < a + b) ∪
        (Finset.range S.card).filter (fun r => a + b ≤ r) = Finset.range S.card := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_range] at hc
    have h1 : ((Finset.range S.card).filter (fun r => r < a + b)).card = min S.card (a + b) := by
      have heq : (Finset.range S.card).filter (fun r => r < a + b) = Finset.range (min S.card (a + b)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [heq, Finset.card_range]
    omega

def solveC {m a : Nat} (c : Fin m → Fin a → Nat) (e z rounds cap : Nat) : Prop :=
  let J := Fin rounds × Fin cap
  let T := J → Option (Fin a)
  ∃ (f : J → T → Option (Fin m)) (decode : T → (Fin m → Fin a)),
    (∀ j : J, ∀ s t : T, (∀ h : J, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
    (∀ t : T, ((Finset.univ : Finset J).filter (fun j => (f j t).isSome)).card ≤ cap) ∧
    ∀ x : Fin m → Fin a, ∀ t : T, (∀ j, f j t = none → t j = none) →
      ((Finset.univ : Finset J).filter (fun j => (f j t).isSome ∧ (t j).isNone)).card ≤ z →
      pastC c x + ((Finset.univ : Finset J).filter (fun j => (t j).isSome ∧
        ∃ i, f j t = some i ∧ t j ≠ some (x i))).card ≤ e →
      decode t = x

lemma count_ansOf_u {a cap : Nat} (S : Finset (Fin cap))
    (topv runv : Fin a) (hne : topv ≠ runv) (mval kmode A B : Nat) (hk0 : kmode ≠ 0)
    (g : Fin cap → Option (Fin a))
    (hg : ∀ k ∈ S, g k =
      if mval = 0 then
        if (S.filter (fun h => h.val < k.val)).card < A then some topv else none
      else if mval = kmode then
        if (S.filter (fun h => h.val < k.val)).card < A then some topv
        else if (S.filter (fun h => h.val < k.val)).card < A + B then some runv
        else none
      else some topv) :
    (S.filter (fun k => g k = some topv)).card = (if mval = 0 ∨ mval = kmode then min S.card A else S.card) ∧
    (S.filter (fun k => g k = some runv)).card = (if mval = kmode then min (S.card - A) B else 0) ∧
    (S.filter (fun k => (g k).isNone)).card =
      (if mval = 0 then S.card - A else if mval = kmode then S.card - (A + B) else 0) := by
  have hsp := rank_split S A B
  by_cases hm0 : mval = 0
  · subst hm0
    have h0k : (0 : Nat) ≠ kmode := hk0.symm
    simp only [ite_true, true_or, h0k, ite_false]
    refine ⟨?_, ?_, ?_⟩
    · have heq : S.filter (fun k => g k = some topv) =
          S.filter (fun k => (S.filter (fun h => h.val < k.val)).card < A) := by
        ext k; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hk, hval⟩; rw [hg k hk] at hval; simp only [ite_true] at hval
          refine ⟨hk, ?_⟩; by_contra hge; simp only [hge, ite_false] at hval; cases hval
        · rintro ⟨hk, hlt⟩; refine ⟨hk, ?_⟩; rw [hg k hk]; simp only [ite_true, hlt]
      rw [heq]; exact hsp.1
    · apply Finset.card_eq_zero.mpr; ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hk, hval⟩; rw [hg k hk] at hval; simp only [ite_true] at hval
      split_ifs at hval
      exact hne (Option.some.inj hval)
    · have heq : S.filter (fun k => (g k).isNone) =
          S.filter (fun k => A + 0 ≤ (S.filter (fun h => h.val < k.val)).card) := by
        ext k; simp only [Finset.mem_filter, Nat.add_zero]; constructor
        · rintro ⟨hk, hval⟩; rw [hg k hk] at hval; simp only [ite_true] at hval
          refine ⟨hk, ?_⟩; by_contra hlt
          have hlt' : (S.filter (fun h => h.val < k.val)).card < A := by omega
          simp only [hlt', ite_true, Option.isNone_some, Bool.false_eq_true] at hval
        · rintro ⟨hk, hge⟩; refine ⟨hk, ?_⟩; rw [hg k hk]
          have hlt' : ¬ ((S.filter (fun h => h.val < k.val)).card < A) := by omega
          simp only [ite_true, hlt', ite_false, Option.isNone_none]
      rw [heq]
      have hsp0 := (rank_split S A 0).2.2
      simpa only [Nat.add_zero] using hsp0
  · by_cases hmk : mval = kmode
    · subst hmk
      simp only [hk0, or_true, ite_true, ite_false]
      refine ⟨?_, ?_, ?_⟩
      · have heq : S.filter (fun k => g k = some topv) =
            S.filter (fun k => (S.filter (fun h => h.val < k.val)).card < A) := by
          ext k; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hk, hval⟩; rw [hg k hk] at hval; simp only [hk0, ite_false, ite_true] at hval
            refine ⟨hk, ?_⟩; by_contra hge; simp only [hge, ite_false] at hval
            split_ifs at hval
            exact hne (Option.some.inj hval).symm
          · rintro ⟨hk, hlt⟩; refine ⟨hk, ?_⟩; rw [hg k hk]; simp only [hk0, ite_false, ite_true, hlt]
        rw [heq]; exact hsp.1
      · have heq : S.filter (fun k => g k = some runv) =
            S.filter (fun k => A ≤ (S.filter (fun h => h.val < k.val)).card ∧
              (S.filter (fun h => h.val < k.val)).card < A + B) := by
          ext k; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hk, hval⟩; rw [hg k hk] at hval; simp only [hk0, ite_false, ite_true] at hval
            refine ⟨hk, ?_⟩
            by_cases h1 : (S.filter (fun h => h.val < k.val)).card < A
            · simp only [h1, ite_true] at hval; exact absurd (Option.some.inj hval) hne
            · simp only [h1, ite_false] at hval
              by_cases h2 : (S.filter (fun h => h.val < k.val)).card < A + B
              · exact ⟨by omega, h2⟩
              · simp only [h2, ite_false] at hval; cases hval
          · rintro ⟨hk, h1, h2⟩; refine ⟨hk, ?_⟩; rw [hg k hk]
            have hlt1 : ¬ ((S.filter (fun h => h.val < k.val)).card < A) := by omega
            simp only [hk0, ite_false, ite_true, hlt1, h2]
        rw [heq]; exact hsp.2.1
      · have heq : S.filter (fun k => (g k).isNone) =
            S.filter (fun k => A + B ≤ (S.filter (fun h => h.val < k.val)).card) := by
          ext k; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hk, hval⟩; rw [hg k hk] at hval; simp only [hk0, ite_false, ite_true] at hval
            refine ⟨hk, ?_⟩; by_contra hlt
            by_cases h1 : (S.filter (fun h => h.val < k.val)).card < A
            · simp only [h1, ite_true, Option.isNone_some, Bool.false_eq_true] at hval
            · have h2 : (S.filter (fun h => h.val < k.val)).card < A + B := by omega
              simp only [h1, ite_false, h2, ite_true, Option.isNone_some, Bool.false_eq_true] at hval
          · rintro ⟨hk, hge⟩; refine ⟨hk, ?_⟩; rw [hg k hk]
            have h1 : ¬ ((S.filter (fun h => h.val < k.val)).card < A) := by omega
            have h2 : ¬ ((S.filter (fun h => h.val < k.val)).card < A + B) := by omega
            simp only [hk0, ite_false, ite_true, h1, h2, Option.isNone_none]
        rw [heq]; exact hsp.2.2
    · simp only [hm0, hmk, or_self, ite_false]
      refine ⟨?_, ?_, ?_⟩
      · have heq : S.filter (fun k => g k = some topv) = S := by
          ext k; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hk; rw [hg k hk]; simp only [hm0, hmk, ite_false]
        rw [heq]
      · apply Finset.card_eq_zero.mpr; ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hk, hval⟩; rw [hg k hk] at hval; simp only [hm0, hmk, ite_false] at hval
        exact hne (Option.some.inj hval)
      · apply Finset.card_eq_zero.mpr; ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hk, hval⟩; rw [hg k hk] at hval; simp only [hm0, hmk, ite_false, Option.isNone_some, Bool.false_eq_true] at hval

open Classical in
lemma lower_bound_build {m a z t s E b1 b2 : Nat}
    (top runner : Fin m → Fin a)
    (u1 u2 : Fin m) (hu12 : u1 ≠ u2)
    (hne1 : top u1 ≠ runner u1) (hne2 : top u2 ≠ runner u2)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hDz : 2 * t * (s + 1) ≤ z) (hDE : 2 * t * (s + 1) + s < E + z)
    (f : (Fin (t + 1) × Fin (b1 + b2 + E + z + s)) →
      ((Fin (t + 1) × Fin (b1 + b2 + E + z + s)) → Option (Fin a)) → Option (Fin m))
    (hnonant : ∀ j, ∀ s1 s2, (∀ h, h.1 < j.1 → s1 h = s2 h) → f j s1 = f j s2)
    (hcap : ∀ tr, ((Finset.univ : Finset (Fin (t + 1) × Fin (b1 + b2 + E + z + s))).filter
      (fun j => (f j tr).isSome)).card ≤ b1 + b2 + E + z + s) :
    ∀ r : Nat, r ≤ t + 1 →
      ∃ (tr : (Fin (t + 1) × Fin (b1 + b2 + E + z + s)) → Option (Fin a))
        (mode r1 r2 z1 z2 run1 run2 : Nat),
        (∀ j, r ≤ j.1.val → tr j = none) ∧
        (∀ j, f j tr = none → tr j = none) ∧
        ((Finset.univ.filter (fun j => j.1.val < r ∧ f j tr = some u1 ∧ tr j = some (top u1))).card = r1) ∧
        ((Finset.univ.filter (fun j => j.1.val < r ∧ f j tr = some u2 ∧ tr j = some (top u2))).card = r2) ∧
        ((Finset.univ.filter (fun j => j.1.val < r ∧ f j tr = some u1 ∧ tr j = some (runner u1))).card = run1) ∧
        ((Finset.univ.filter (fun j => j.1.val < r ∧ f j tr = some u2 ∧ tr j = some (runner u2))).card = run2) ∧
        ((Finset.univ.filter (fun j => j.1.val < r ∧ f j tr = some u1 ∧ (tr j).isNone)).card = z1) ∧
        ((Finset.univ.filter (fun j => j.1.val < r ∧ f j tr = some u2 ∧ (tr j).isNone)).card = z2) ∧
        (∀ j, j.1.val < r → ∀ i, f j tr = some i → i ≠ u1 → i ≠ u2 → tr j = some (top i)) ∧
        (∀ j, j.1.val < r → f j tr = some u1 → tr j = some (top u1) ∨ tr j = some (runner u1) ∨ tr j = none) ∧
        (∀ j, j.1.val < r → f j tr = some u2 → tr j = some (top u2) ∨ tr j = some (runner u2) ∨ tr j = none) ∧
        run1 ≤ E ∧ run2 ≤ E ∧
        ((mode = 0 ∧ r ≤ t ∧ r1 ≤ b1 - 1 ∧ r2 ≤ b2 - 1 ∧ run1 = 0 ∧ run2 = 0 ∧ z1 + z2 ≤ 2 * r * (s + 1)) ∨
         (mode = 1 ∧ r1 ≤ b1 - 1 ∧ run2 = 0 ∧
           (r1 + z1 + run1 ≤ b1 - 1 + E + (z - z2) → z1 + z2 ≤ z) ∧
           (r = t + 1 → z1 + z2 ≤ z) ∧
           (r ≤ t → b2 + s + 1 + z2 ≤ (Finset.univ.filter (fun j => j.1.val < r ∧ f j tr = some u2)).card)) ∨
         (mode = 2 ∧ r2 ≤ b2 - 1 ∧ run1 = 0 ∧
           (r2 + z2 + run2 ≤ b2 - 1 + E + (z - z1) → z1 + z2 ≤ z) ∧
           (r = t + 1 → z1 + z2 ≤ z) ∧
           (r ≤ t → b1 + s + 1 + z1 ≤ (Finset.univ.filter (fun j => j.1.val < r ∧ f j tr = some u1)).card))) := by
  let cap := b1 + b2 + E + z + s
  let J := Fin (t + 1) × Fin cap
  let T := J → Option (Fin a)
  let ansOf (mode : Nat) (r1 r2 run1 run2 : Nat)
      (S1 S2 : Finset (Fin cap)) (k : Fin cap) (q : Option (Fin m)) : Option (Fin a) :=
    match q with
    | none => none
    | some i =>
      if i = u1 then
        if mode = 0 then
          if (S1.filter (fun h => h.val < k.val)).card < b1 - 1 - r1 then some (top u1) else none
        else if mode = 1 then
          if (S1.filter (fun h => h.val < k.val)).card < b1 - 1 - r1 then some (top u1)
          else if (S1.filter (fun h => h.val < k.val)).card < (b1 - 1 - r1) + (E - run1) then some (runner u1)
          else none
        else some (top u1)
      else if i = u2 then
        if mode = 0 then
          if (S2.filter (fun h => h.val < k.val)).card < b2 - 1 - r2 then some (top u2) else none
        else if mode = 2 then
          if (S2.filter (fun h => h.val < k.val)).card < b2 - 1 - r2 then some (top u2)
          else if (S2.filter (fun h => h.val < k.val)).card < (b2 - 1 - r2) + (E - run2) then some (runner u2)
          else none
        else some (top u2)
      else some (top i)
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨fun _ => none, 0, 0, 0, 0, 0, 0, 0,
      fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_,
      fun j hj => by omega, fun j hj => by omega, fun j hj => by omega,
      by omega, by omega, Or.inl ⟨rfl, by omega, by omega, by omega, rfl, rfl, by omega⟩⟩
    all_goals
      simp
  | succ r ih =>
    intro hr
    obtain ⟨tr0, mode, r1, r2, z1, z2, run1, run2, hzero0, hnone0, hr1, hr2, hrun1, hrun2, hz1, hz2,
      hother0, hu1_vals0, hu2_vals0, hrun1_le, hrun2_le, hmode0⟩ := ih (by omega)
    let rf : Fin (t + 1) := ⟨r, by omega⟩
    let S1 : Finset (Fin cap) := Finset.univ.filter (fun k => f (rf, k) tr0 = some u1)
    let S2 : Finset (Fin cap) := Finset.univ.filter (fun k => f (rf, k) tr0 = some u2)
    let q1 := S1.card
    let q2 := S2.card
    let nextMode : Nat :=
      if mode ≠ 0 then mode
      else if r < t then
        if r1 + q1 ≤ b1 + s ∧ r2 + q2 ≤ b2 + s then 0
        else if b1 + s < r1 + q1 then 2
        else 1
      else
        if r1 + z1 + q1 + z2 < b1 + E + z then 1 else 2
    let tr1 : T := fun j =>
      if j.1 = rf then ansOf nextMode r1 r2 run1 run2 S1 S2 j.2 (f (rf, j.2) tr0)
      else tr0 j
    have hf_eq : ∀ j : J, j.1.val ≤ r → f j tr1 = f j tr0 := by
      intro j hj
      apply hnonant j tr1 tr0
      intro h hh
      have hne : h.1 ≠ rf := fun heq => by
        have := congrArg Fin.val heq; dsimp only [rf] at this; omega
      dsimp only [tr1]
      simp only [hne, ite_false]
    have htr_lt : ∀ j : J, j.1.val < r → tr1 j = tr0 j := by
      intro j hj
      have hne : j.1 ≠ rf := fun heq => by
        have := congrArg Fin.val heq; dsimp only [rf] at this; omega
      dsimp only [tr1]; simp only [hne, ite_false]
    have hzero1 : ∀ j : J, r + 1 ≤ j.1.val → tr1 j = none := by
      intro j hj
      have hne : j.1 ≠ rf := fun heq => by
        have := congrArg Fin.val heq; dsimp only [rf] at this; omega
      dsimp only [tr1]; simp only [hne, ite_false]
      exact hzero0 j (by omega)
    have hnone1 : ∀ j : J, f j tr1 = none → tr1 j = none := by
      intro j hj
      by_cases hlt : j.1.val < r
      · rw [htr_lt j hlt]
        rw [hf_eq j (by omega)] at hj
        exact hnone0 j hj
      · by_cases heq : j.1 = rf
        · dsimp only [tr1]
          simp only [heq, ite_true]
          have hf0 : f (rf, j.2) tr0 = none := by
            have hj_eq : j = (rf, j.2) := Prod.ext heq rfl
            have := hf_eq j (le_of_eq (congrArg Fin.val heq))
            rw [hj_eq] at this hj
            exact this.symm.trans hj
          rw [hf0]
        · exact hzero1 j (by have : j.1.val ≠ r := fun h => heq (Fin.ext h); omega)
    have hsplit_card : ∀ (P : J → Prop) [DecidablePred P],
        (Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ P j)).card =
        (Finset.univ.filter (fun j : J => j.1.val < r ∧ P j)).card +
        (Finset.univ.filter (fun k : Fin cap => P (rf, k))).card := by
      intro P _
      have hun : Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ P j) =
          Finset.univ.filter (fun j : J => j.1.val < r ∧ P j) ∪
          (Finset.univ.filter (fun k : Fin cap => P (rf, k))).image (fun k => (rf, k)) := by
        ext ⟨r', k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hlt, hP⟩
          by_cases h : r'.val < r
          · left; exact ⟨h, hP⟩
          · right
            have hr' : r' = rf := Fin.ext (by dsimp only [rf]; omega)
            subst hr'
            exact ⟨k, hP, rfl⟩
        · rintro (⟨hlt, hP⟩ | ⟨k', hP, heq⟩)
          · exact ⟨by omega, hP⟩
          · cases heq; exact ⟨by dsimp only [rf]; omega, hP⟩
      have hdisj : Disjoint (Finset.univ.filter (fun j : J => j.1.val < r ∧ P j))
          ((Finset.univ.filter (fun k : Fin cap => P (rf, k))).image (fun k => (rf, k))) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have hlt := (Finset.mem_filter.mp h1).2.1
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
        dsimp only [rf] at hlt; omega
      rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective]
      intro k1 k2 h; exact congrArg Prod.snd h
    let dr1 := if nextMode = 0 ∨ nextMode = 1 then min q1 (b1 - 1 - r1) else q1
    let drun1 := if nextMode = 1 then min (q1 - (b1 - 1 - r1)) (E - run1) else 0
    let dz1 := if nextMode = 0 then q1 - (b1 - 1 - r1)
               else if nextMode = 1 then q1 - ((b1 - 1 - r1) + (E - run1)) else 0
    let dr2 := if nextMode = 0 ∨ nextMode = 2 then min q2 (b2 - 1 - r2) else q2
    let drun2 := if nextMode = 2 then min (q2 - (b2 - 1 - r2)) (E - run2) else 0
    let dz2 := if nextMode = 0 then q2 - (b2 - 1 - r2)
               else if nextMode = 2 then q2 - ((b2 - 1 - r2) + (E - run2)) else 0
    have htr1_u1 : ∀ k ∈ S1,
        tr1 (rf, k) =
          if nextMode = 0 then
            if (S1.filter (fun h => h.val < k.val)).card < b1 - 1 - r1 then some (top u1) else none
          else if nextMode = 1 then
            if (S1.filter (fun h => h.val < k.val)).card < b1 - 1 - r1 then some (top u1)
            else if (S1.filter (fun h => h.val < k.val)).card < (b1 - 1 - r1) + (E - run1) then some (runner u1)
            else none
          else some (top u1) := by
      intro k hk
      have hfk : f (rf, k) tr0 = some u1 := (Finset.mem_filter.mp hk).2
      dsimp only [tr1]
      simp only [ite_true, hfk, ansOf]
    have htr1_u2 : ∀ k ∈ S2,
        tr1 (rf, k) =
          if nextMode = 0 then
            if (S2.filter (fun h => h.val < k.val)).card < b2 - 1 - r2 then some (top u2) else none
          else if nextMode = 2 then
            if (S2.filter (fun h => h.val < k.val)).card < b2 - 1 - r2 then some (top u2)
            else if (S2.filter (fun h => h.val < k.val)).card < (b2 - 1 - r2) + (E - run2) then some (runner u2)
            else none
          else some (top u2) := by
      intro k hk
      have hfk : f (rf, k) tr0 = some u2 := (Finset.mem_filter.mp hk).2
      dsimp only [tr1]
      simp only [ite_true, hfk, ansOf, hu12.symm, ite_false]
    have hc1 := count_ansOf_u S1 (top u1) (runner u1) hne1 nextMode 1 (b1 - 1 - r1) (E - run1)
      (by omega) (fun k => tr1 (rf, k)) htr1_u1
    have hc2 := count_ansOf_u S2 (top u2) (runner u2) hne2 nextMode 2 (b2 - 1 - r2) (E - run2)
      (by omega) (fun k => tr1 (rf, k)) htr1_u2
    have hnew_r1 : (Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u1 ∧ tr1 (rf, k) = some (top u1))).card = dr1 := by
      have heq : Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u1 ∧ tr1 (rf, k) = some (top u1)) =
          S1.filter (fun k => tr1 (rf, k) = some (top u1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1]; rw [hf_eq (rf, k) (le_refl r)]
      rw [heq]; exact hc1.1
    have hnew_run1 : (Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u1 ∧ tr1 (rf, k) = some (runner u1))).card = drun1 := by
      have heq : Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u1 ∧ tr1 (rf, k) = some (runner u1)) =
          S1.filter (fun k => tr1 (rf, k) = some (runner u1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1]; rw [hf_eq (rf, k) (le_refl r)]
      rw [heq]; exact hc1.2.1
    have hnew_z1 : (Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u1 ∧ (tr1 (rf, k)).isNone)).card = dz1 := by
      have heq : Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u1 ∧ (tr1 (rf, k)).isNone) =
          S1.filter (fun k => (tr1 (rf, k)).isNone) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1]; rw [hf_eq (rf, k) (le_refl r)]
      rw [heq]; exact hc1.2.2
    have hnew_r2 : (Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u2 ∧ tr1 (rf, k) = some (top u2))).card = dr2 := by
      have heq : Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u2 ∧ tr1 (rf, k) = some (top u2)) =
          S2.filter (fun k => tr1 (rf, k) = some (top u2)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2]; rw [hf_eq (rf, k) (le_refl r)]
      rw [heq]; exact hc2.1
    have hnew_run2 : (Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u2 ∧ tr1 (rf, k) = some (runner u2))).card = drun2 := by
      have heq : Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u2 ∧ tr1 (rf, k) = some (runner u2)) =
          S2.filter (fun k => tr1 (rf, k) = some (runner u2)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2]; rw [hf_eq (rf, k) (le_refl r)]
      rw [heq]; exact hc2.2.1
    have hnew_z2 : (Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u2 ∧ (tr1 (rf, k)).isNone)).card = dz2 := by
      have heq : Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u2 ∧ (tr1 (rf, k)).isNone) =
          S2.filter (fun k => (tr1 (rf, k)).isNone) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2]; rw [hf_eq (rf, k) (le_refl r)]
      rw [heq]; exact hc2.2.2
    have htot_u1_prev : (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1)).card = r1 + run1 + z1 := by
      rw [← hr1, ← hrun1, ← hz1]
      have hdisj1 : Disjoint
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1 ∧ tr0 j = some (top u1)))
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1 ∧ tr0 j = some (runner u1))) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact hne1 (Option.some.inj ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2))
      have hdisj2 : Disjoint
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1 ∧ tr0 j = some (top u1)) ∪
           Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1 ∧ tr0 j = some (runner u1)))
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1 ∧ (tr0 j).isNone)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have hn := (Finset.mem_filter.mp h2).2.2.2
        rcases Finset.mem_union.mp h1 with ha | hb
        · rw [(Finset.mem_filter.mp ha).2.2.2] at hn; simp at hn
        · rw [(Finset.mem_filter.mp hb).2.2.2] at hn; simp at hn
      have hun : Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1) =
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1 ∧ tr0 j = some (top u1)) ∪
           Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1 ∧ tr0 j = some (runner u1))) ∪
          Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1 ∧ (tr0 j).isNone) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hlt, hfu⟩
          rcases hu1_vals0 j hlt hfu with h | h | h
          · left; left; exact ⟨hlt, hfu, h⟩
          · left; right; exact ⟨hlt, hfu, h⟩
          · right; exact ⟨hlt, hfu, by rw [h]; rfl⟩
        · rintro ((⟨hlt, hfu, _⟩ | ⟨hlt, hfu, _⟩) | ⟨hlt, hfu, _⟩) <;> exact ⟨hlt, hfu⟩
      rw [hun, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    have htot_u2_prev : (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2)).card = r2 + run2 + z2 := by
      rw [← hr2, ← hrun2, ← hz2]
      have hdisj1 : Disjoint
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2 ∧ tr0 j = some (top u2)))
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2 ∧ tr0 j = some (runner u2))) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact hne2 (Option.some.inj ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2))
      have hdisj2 : Disjoint
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2 ∧ tr0 j = some (top u2)) ∪
           Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2 ∧ tr0 j = some (runner u2)))
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2 ∧ (tr0 j).isNone)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have hn := (Finset.mem_filter.mp h2).2.2.2
        rcases Finset.mem_union.mp h1 with ha | hb
        · rw [(Finset.mem_filter.mp ha).2.2.2] at hn; simp at hn
        · rw [(Finset.mem_filter.mp hb).2.2.2] at hn; simp at hn
      have hun : Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2) =
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2 ∧ tr0 j = some (top u2)) ∪
           Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2 ∧ tr0 j = some (runner u2))) ∪
          Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2 ∧ (tr0 j).isNone) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hlt, hfu⟩
          rcases hu2_vals0 j hlt hfu with h | h | h
          · left; left; exact ⟨hlt, hfu, h⟩
          · left; right; exact ⟨hlt, hfu, h⟩
          · right; exact ⟨hlt, hfu, by rw [h]; rfl⟩
        · rintro ((⟨hlt, hfu, _⟩ | ⟨hlt, hfu, _⟩) | ⟨hlt, hfu, _⟩) <;> exact ⟨hlt, hfu⟩
      rw [hun, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    have htot_u1_now : (Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ f j tr1 = some u1)).card = r1 + run1 + z1 + q1 := by
      rw [hsplit_card (fun j => f j tr1 = some u1)]
      have hp1 : Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr1 = some u1) =
          Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hlt, h⟩ <;> exact ⟨hlt, by rw [hf_eq j (by omega)] at *; exact h⟩
      have hp2 : Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u1) = S1 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1]
        rw [hf_eq (rf, k) (le_refl r)]
      rw [hp1, hp2, htot_u1_prev]
    have htot_u2_now : (Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ f j tr1 = some u2)).card = r2 + run2 + z2 + q2 := by
      rw [hsplit_card (fun j => f j tr1 = some u2)]
      have hp1 : Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr1 = some u2) =
          Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr0 = some u2) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hlt, h⟩ <;> exact ⟨hlt, by rw [hf_eq j (by omega)] at *; exact h⟩
      have hp2 : Finset.univ.filter (fun k : Fin cap => f (rf, k) tr1 = some u2) = S2 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2]
        rw [hf_eq (rf, k) (le_refl r)]
      rw [hp1, hp2, htot_u2_prev]
    have hsum_cap : (r1 + run1 + z1 + q1) + (r2 + run2 + z2 + q2) ≤ cap := by
      rw [← htot_u1_now, ← htot_u2_now]
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ f j tr1 = some u1))
          (Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ f j tr1 = some u2)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact hu12 (Option.some.inj ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))
      have hsub : Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ f j tr1 = some u1) ∪
          Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ f j tr1 = some u2) ⊆
          Finset.univ.filter (fun j : J => (f j tr1).isSome) := by
        intro j hj
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
      calc _ = (Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ f j tr1 = some u1) ∪
            Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ f j tr1 = some u2)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ.filter (fun j : J => (f j tr1).isSome)).card := Finset.card_le_card hsub
        _ ≤ cap := hcap tr1
    have hupd_eq : ∀ (P Q : J → Prop) [DecidablePred P] [DecidablePred Q],
        (∀ j : J, j.1.val < r → (P j ↔ Q j)) →
        (Finset.univ.filter (fun j : J => j.1.val < r ∧ P j)).card =
        (Finset.univ.filter (fun j : J => j.1.val < r ∧ Q j)).card := by
      intro P Q _ _ hPQ; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right (hPQ j)
    refine ⟨tr1, nextMode, r1 + dr1, r2 + dr2, z1 + dz1, z2 + dz2, run1 + drun1, run2 + drun2,
      hzero1, hnone1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsplit_card, hnew_r1, hupd_eq _ (fun j => f j tr0 = some u1 ∧ tr0 j = some (top u1)) (fun j hlt => by rw [hf_eq j (by omega), htr_lt j hlt]), hr1]
    · rw [hsplit_card, hnew_r2, hupd_eq _ (fun j => f j tr0 = some u2 ∧ tr0 j = some (top u2)) (fun j hlt => by rw [hf_eq j (by omega), htr_lt j hlt]), hr2]
    · rw [hsplit_card, hnew_run1, hupd_eq _ (fun j => f j tr0 = some u1 ∧ tr0 j = some (runner u1)) (fun j hlt => by rw [hf_eq j (by omega), htr_lt j hlt]), hrun1]
    · rw [hsplit_card, hnew_run2, hupd_eq _ (fun j => f j tr0 = some u2 ∧ tr0 j = some (runner u2)) (fun j hlt => by rw [hf_eq j (by omega), htr_lt j hlt]), hrun2]
    · rw [hsplit_card, hnew_z1, hupd_eq _ (fun j => f j tr0 = some u1 ∧ (tr0 j).isNone) (fun j hlt => by rw [hf_eq j (by omega), htr_lt j hlt]), hz1]
    · rw [hsplit_card, hnew_z2, hupd_eq _ (fun j => f j tr0 = some u2 ∧ (tr0 j).isNone) (fun j hlt => by rw [hf_eq j (by omega), htr_lt j hlt]), hz2]
    · intro j hj i hfi hne1' hne2'
      by_cases hlt : j.1.val < r
      · rw [htr_lt j hlt]; exact hother0 j hlt i (hf_eq j (by omega) ▸ hfi) hne1' hne2'
      · have hjr : j.1 = rf := Fin.ext (by dsimp only [rf]; omega)
        have hj_eq : j = (rf, j.2) := Prod.ext hjr rfl
        dsimp only [tr1]; simp only [hjr, ite_true]
        have hfi0 : f (rf, j.2) tr0 = some i := by
          have := hf_eq j (by omega); rw [hj_eq] at this hfi; exact this.symm.trans hfi
        rw [hfi0]; dsimp only [ansOf]; simp only [hne1', hne2', ite_false]
    · intro j hj hfu
      by_cases hlt : j.1.val < r
      · rw [htr_lt j hlt]; exact hu1_vals0 j hlt (hf_eq j (by omega) ▸ hfu)
      · have hjr : j.1 = rf := Fin.ext (by dsimp only [rf]; omega)
        have hj_eq : j = (rf, j.2) := Prod.ext hjr rfl
        have hmem : j.2 ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := hf_eq j (by omega); rw [hj_eq] at this hfu; exact this.symm.trans hfu⟩
        have h1 := htr1_u1 j.2 hmem
        rw [hj_eq, h1]
        split_ifs <;> simp
    · intro j hj hfu
      by_cases hlt : j.1.val < r
      · rw [htr_lt j hlt]; exact hu2_vals0 j hlt (hf_eq j (by omega) ▸ hfu)
      · have hjr : j.1 = rf := Fin.ext (by dsimp only [rf]; omega)
        have hj_eq : j = (rf, j.2) := Prod.ext hjr rfl
        have hmem : j.2 ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := hf_eq j (by omega); rw [hj_eq] at this hfu; exact this.symm.trans hfu⟩
        have h2 := htr1_u2 j.2 hmem
        rw [hj_eq, h2]
        split_ifs <;> simp
    · dsimp only [drun1]; split_ifs <;> omega
    · dsimp only [drun2]; split_ifs <;> omega
    · rcases hmode0 with ⟨hm0, hrt, hr1_le, hr2_le, hru1, hru2, hz_le⟩ | ⟨hm1, hr1_le, hru2, hz_imp, _, hlt_u2⟩ | ⟨hm2, hr2_le, hru1, hz_imp, _, hlt_u1⟩
      · by_cases hrt' : r < t
        · by_cases hstay : r1 + q1 ≤ b1 + s ∧ r2 + q2 ≤ b2 + s
          · left
            have hnm : nextMode = 0 := by dsimp only [nextMode]; simp [hm0, hrt', hstay]
            refine ⟨hnm, by omega, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [dr1]; simp only [hnm, true_or, ite_true]; omega
            · dsimp only [dr2]; simp only [hnm, true_or, ite_true]; omega
            · dsimp only [drun1]; simp [hnm, hru1]
            · dsimp only [drun2]; simp [hnm, hru2]
            · dsimp only [dz1, dz2]; simp only [hnm, ite_true]
              have h1 : q1 - (b1 - 1 - r1) ≤ s + 1 := by omega
              have h2 : q2 - (b2 - 1 - r2) ≤ s + 1 := by omega
              have hmul : 2 * (r + 1) * (s + 1) = 2 * r * (s + 1) + 2 * (s + 1) := by ring
              omega
          · by_cases hov1 : b1 + s < r1 + q1
            · right; right
              have hnm : nextMode = 2 := by dsimp only [nextMode]; simp [hm0, hrt', hstay, hov1]
              refine ⟨hnm, ?_, ?_, ?_, ?_, ?_⟩
              · dsimp only [dr2]; simp only [hnm, or_true, ite_true]; omega
              · dsimp only [drun1]; simp [hnm, hru1]
              · intro hle
                dsimp only [dz1, dz2, dr2, drun2] at hle ⊢
                simp only [hnm, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false, ite_true, or_true] at hle ⊢
                have : z1 + z2 ≤ z := by
                  have : 2 * r * (s + 1) ≤ 2 * t * (s + 1) := Nat.mul_le_mul_right _ (by omega)
                  omega
                omega
              · intro hlast; omega
              · intro _
                rw [htot_u1_now]
                dsimp only [dz1]; simp only [hnm, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false]
                omega
            · right; left
              have hnm : nextMode = 1 := by dsimp only [nextMode]; simp [hm0, hrt', hstay, hov1]
              have hov2 : b2 + s < r2 + q2 := by omega
              refine ⟨hnm, ?_, ?_, ?_, ?_, ?_⟩
              · dsimp only [dr1]; simp only [hnm, or_true, ite_true]; omega
              · dsimp only [drun2]; simp [hnm, hru2]
              · intro hle
                dsimp only [dz1, dz2, dr1, drun1] at hle ⊢
                simp only [hnm, show ¬ (1 = 0) by omega, show ¬ (1 = 2) by omega, ite_false, ite_true, or_true] at hle ⊢
                have : z1 + z2 ≤ z := by
                  have : 2 * r * (s + 1) ≤ 2 * t * (s + 1) := Nat.mul_le_mul_right _ (by omega)
                  omega
                omega
              · intro hlast; omega
              · intro _
                rw [htot_u2_now]
                dsimp only [dz2]; simp only [hnm, show ¬ (1 = 0) by omega, show ¬ (1 = 2) by omega, ite_false]
                omega
        · have hreq : r = t := by omega
          rw [hreq] at hz_le
          by_cases hk1 : r1 + z1 + q1 + z2 < b1 + E + z
          · right; left
            have hnm : nextMode = 1 := by dsimp only [nextMode]; simp [hm0, hrt', hk1]
            refine ⟨hnm, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [dr1]; simp only [hnm, or_true, ite_true]; omega
            · dsimp only [drun2]; simp [hnm, hru2]
            · intro _
              dsimp only [dz1, dz2]; simp only [hnm, show ¬ (1 = 0) by omega, show ¬ (1 = 2) by omega, ite_false, ite_true]
              omega
            · intro _
              dsimp only [dz1, dz2]; simp only [hnm, show ¬ (1 = 0) by omega, show ¬ (1 = 2) by omega, ite_false, ite_true]
              omega
            · intro hle; omega
          · right; right
            have hnm : nextMode = 2 := by dsimp only [nextMode]; simp [hm0, hrt', hk1]
            have hk2 : r2 + z2 + q2 + z1 < b2 + E + z := by omega
            refine ⟨hnm, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [dr2]; simp only [hnm, or_true, ite_true]; omega
            · dsimp only [drun1]; simp [hnm, hru1]
            · intro _
              dsimp only [dz1, dz2]; simp only [hnm, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false, ite_true]
              omega
            · intro _
              dsimp only [dz1, dz2]; simp only [hnm, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false, ite_true]
              omega
            · intro hle; omega
      · right; left
        have hnm : nextMode = 1 := by dsimp only [nextMode]; simp [hm1]
        have hprev_u2 : b2 + s + 1 + z2 ≤ r2 + run2 + z2 := by
          rw [← htot_u2_prev]; exact hlt_u2 (by omega)
        have hcap1 : r1 + run1 + z1 + q1 ≤ b1 - 1 + E + (z - z2) := by omega
        refine ⟨hnm, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [dr1]; simp only [hnm, or_true, ite_true]; omega
        · dsimp only [drun2]; simp [hnm, hru2]
        · intro _
          dsimp only [dz1, dz2]; simp only [hnm, show ¬ (1 = 0) by omega, show ¬ (1 = 2) by omega, ite_false, ite_true]
          have hz0 : z1 + z2 ≤ z := hz_imp (by omega)
          omega
        · intro _
          dsimp only [dz1, dz2]; simp only [hnm, show ¬ (1 = 0) by omega, show ¬ (1 = 2) by omega, ite_false, ite_true]
          have hz0 : z1 + z2 ≤ z := hz_imp (by omega)
          omega
        · intro _
          rw [htot_u2_now]
          dsimp only [dz2]; simp only [hnm, show ¬ (1 = 0) by omega, show ¬ (1 = 2) by omega, ite_false]
          omega
      · right; right
        have hnm : nextMode = 2 := by dsimp only [nextMode]; simp [hm2]
        have hprev_u1 : b1 + s + 1 + z1 ≤ r1 + run1 + z1 := by
          rw [← htot_u1_prev]; exact hlt_u1 (by omega)
        have hcap2 : r2 + run2 + z2 + q2 ≤ b2 - 1 + E + (z - z1) := by omega
        refine ⟨hnm, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [dr2]; simp only [hnm, or_true, ite_true]; omega
        · dsimp only [drun1]; simp [hnm, hru1]
        · intro _
          dsimp only [dz1, dz2]; simp only [hnm, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false, ite_true]
          have hz0 : z1 + z2 ≤ z := hz_imp (by omega)
          omega
        · intro _
          dsimp only [dz1, dz2]; simp only [hnm, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false, ite_true]
          have hz0 : z1 + z2 ≤ z := hz_imp (by omega)
          omega
        · intro _
          rw [htot_u1_now]
          dsimp only [dz1]; simp only [hnm, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false]
          omega

lemma lower_bound {m a e z t s : Nat}
    (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a)
    (htop : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i))
    (he : pastC c top ≤ e)
    (u1 u2 : Fin m) (hu12 : u1 ≠ u2)
    (hu1 : gapC c top runner u1 ≤ e - pastC c top)
    (hu2 : gapC c top runner u2 ≤ e - pastC c top)
    (hDz : 2 * t * (s + 1) ≤ z)
    (hDE : 2 * t * (s + 1) + s < (e - pastC c top) + z) :
    ¬ solveC c e z (t + 1) ((e - pastC c top + 1 - gapC c top runner u1) +
      (e - pastC c top + 1 - gapC c top runner u2) + (e - pastC c top) + z + s) := by
  set E := e - pastC c top
  set b1 := E + 1 - gapC c top runner u1
  set b2 := E + 1 - gapC c top runner u2
  set cap := b1 + b2 + E + z + s
  have hb1 : 1 ≤ b1 := by omega
  have hb2 : 1 ≤ b2 := by omega
  rintro ⟨f, decode, hnonant, hcap, hdec⟩
  let J := Fin (t + 1) × Fin cap
  let T := J → Option (Fin a)
  obtain ⟨tr, mode, r1, r2, z1, z2, run1, run2, _, hnone, hr1, hr2, hrun1, hrun2, hz1, hz2,
    hother, hu1_vals, hu2_vals, hrun1_le, hrun2_le, hmode⟩ :=
    lower_bound_build top runner u1 u2 hu12 (htop u1).1 (htop u2).1 hb1 hb2 hDz hDE f hnonant hcap (t + 1) (le_refl _)
  have heras_eq : (Finset.univ.filter (fun j : J => (f j tr).isSome ∧ (tr j).isNone)).card = z1 + z2 := by
    rw [← hz1, ← hz2]
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u1 ∧ (tr j).isNone))
        (Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u2 ∧ (tr j).isNone)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact hu12 (Option.some.inj ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1))
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hjlt : j.1.val < t + 1 := j.1.isLt
    constructor
    · rintro ⟨hs, hn⟩
      cases hfj : f j tr with
      | none => rw [hfj] at hs; simp at hs
      | some i =>
        by_cases h1 : i = u1
        · subst h1; left; exact ⟨hjlt, rfl, hn⟩
        · by_cases h2 : i = u2
          · subst h2; right; exact ⟨hjlt, rfl, hn⟩
          · have ho := hother j hjlt i hfj h1 h2
            rw [ho] at hn; simp at hn
    · rintro (⟨_, h, hn⟩ | ⟨_, h, hn⟩) <;> exact ⟨by rw [h]; rfl, hn⟩
  rcases hmode with ⟨_, hlt, _⟩ | ⟨_, hr1_le, hru2, _, hz_le, _⟩ | ⟨_, hr2_le, hru1, _, hz_le, _⟩
  · omega
  · have hz_ok : (Finset.univ.filter (fun j : J => (f j tr).isSome ∧ (tr j).isNone)).card ≤ z := by
      rw [heras_eq]; exact hz_le rfl
    have hdec_top : decode tr = top := by
      apply hdec top tr hnone hz_ok
      refine (Nat.add_le_add_left (m := run1) ?_ (pastC c top)).trans (by omega)
      rw [← hrun1]
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hs, i, hfi, hne⟩ := (Finset.mem_filter.mp hj).2
      have hjlt := j.1.isLt
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, ?_⟩
      by_cases h1 : i = u1
      · rw [h1] at hfi hne
        rcases hu1_vals j hjlt hfi with h | h | h
        · exact absurd h hne
        · exact ⟨hfi, h⟩
        · rw [h] at hs; simp at hs
      · by_cases h2 : i = u2
        · rw [h2] at hfi hne
          rcases hu2_vals j hjlt hfi with h | h | h
          · exact absurd h hne
          · have hm : j ∈ Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u2 ∧ tr j = some (runner u2)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, hfi, h⟩
            have hc : 0 < (Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u2 ∧ tr j = some (runner u2))).card :=
              Finset.card_pos.mpr ⟨j, hm⟩
            rw [hrun2] at hc; omega
          · rw [h] at hs; simp at hs
        · exact absurd (hother j hjlt i hfi h1 h2) hne
    let y := Function.update top u1 (runner u1)
    have hdec_y : decode tr = y := by
      apply hdec y tr hnone hz_ok
      have hpast := pastC_update_runner c top runner htop u1
      refine (Nat.add_le_add (le_of_eq hpast) (d := r1) ?_).trans (by omega)
      rw [← hr1]
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hs, i, hfi, hne⟩ := (Finset.mem_filter.mp hj).2
      have hjlt := j.1.isLt
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, ?_⟩
      by_cases h1 : i = u1
      · rw [h1] at hfi hne
        have hy1 : y u1 = runner u1 := Function.update_self u1 (runner u1) top
        rw [hy1] at hne
        rcases hu1_vals j hjlt hfi with h | h | h
        · exact ⟨hfi, h⟩
        · exact absurd h hne
        · rw [h] at hs; simp at hs
      · have hyi : y i = top i := Function.update_of_ne h1 (runner u1) top
        rw [hyi] at hne
        by_cases h2 : i = u2
        · rw [h2] at hfi hne
          rcases hu2_vals j hjlt hfi with h | h | h
          · exact absurd h hne
          · have hm : j ∈ Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u2 ∧ tr j = some (runner u2)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, hfi, h⟩
            have hc : 0 < (Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u2 ∧ tr j = some (runner u2))).card :=
              Finset.card_pos.mpr ⟨j, hm⟩
            rw [hrun2] at hc; omega
          · rw [h] at hs; simp at hs
        · exact absurd (hother j hjlt i hfi h1 h2) hne
    have hty : top = y := hdec_top.symm.trans hdec_y
    have h1 := congrFun hty u1
    dsimp only [y] at h1; rw [Function.update_self] at h1
    exact (htop u1).1 h1
  · have hz_ok : (Finset.univ.filter (fun j : J => (f j tr).isSome ∧ (tr j).isNone)).card ≤ z := by
      rw [heras_eq]; exact hz_le rfl
    have hdec_top : decode tr = top := by
      apply hdec top tr hnone hz_ok
      refine (Nat.add_le_add_left (m := run2) ?_ (pastC c top)).trans (by omega)
      rw [← hrun2]
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hs, i, hfi, hne⟩ := (Finset.mem_filter.mp hj).2
      have hjlt := j.1.isLt
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, ?_⟩
      by_cases h2 : i = u2
      · rw [h2] at hfi hne
        rcases hu2_vals j hjlt hfi with h | h | h
        · exact absurd h hne
        · exact ⟨hfi, h⟩
        · rw [h] at hs; simp at hs
      · by_cases h1 : i = u1
        · rw [h1] at hfi hne
          rcases hu1_vals j hjlt hfi with h | h | h
          · exact absurd h hne
          · have hm : j ∈ Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u1 ∧ tr j = some (runner u1)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, hfi, h⟩
            have hc : 0 < (Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u1 ∧ tr j = some (runner u1))).card :=
              Finset.card_pos.mpr ⟨j, hm⟩
            rw [hrun1] at hc; omega
          · rw [h] at hs; simp at hs
        · exact absurd (hother j hjlt i hfi h1 h2) hne
    let y := Function.update top u2 (runner u2)
    have hdec_y : decode tr = y := by
      apply hdec y tr hnone hz_ok
      have hpast := pastC_update_runner c top runner htop u2
      refine (Nat.add_le_add (le_of_eq hpast) (d := r2) ?_).trans (by omega)
      rw [← hr2]
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hs, i, hfi, hne⟩ := (Finset.mem_filter.mp hj).2
      have hjlt := j.1.isLt
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, ?_⟩
      by_cases h2 : i = u2
      · rw [h2] at hfi hne
        have hy2 : y u2 = runner u2 := Function.update_self u2 (runner u2) top
        rw [hy2] at hne
        rcases hu2_vals j hjlt hfi with h | h | h
        · exact ⟨hfi, h⟩
        · exact absurd h hne
        · rw [h] at hs; simp at hs
      · have hyi : y i = top i := Function.update_of_ne h2 (runner u2) top
        rw [hyi] at hne
        by_cases h1 : i = u1
        · rw [h1] at hfi hne
          rcases hu1_vals j hjlt hfi with h | h | h
          · exact absurd h hne
          · have hm : j ∈ Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u1 ∧ tr j = some (runner u1)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, hfi, h⟩
            have hc : 0 < (Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ f j tr = some u1 ∧ tr j = some (runner u1))).card :=
              Finset.card_pos.mpr ⟨j, hm⟩
            rw [hrun1] at hc; omega
          · rw [h] at hs; simp at hs
        · exact absurd (hother j hjlt i hfi h1 h2) hne
    have hty : top = y := hdec_top.symm.trans hdec_y
    have h2 := congrFun hty u2
    dsimp only [y] at h2; rw [Function.update_self] at h2
    exact (htop u2).1 h2

def mkRound {m cap : Nat} (u1 u2 : Fin m) (q1 q2 : Nat) (k : Fin cap) : Option (Fin m) :=
  if k.val < q1 then some u1
  else if k.val < q1 + q2 then some u2
  else none

open Classical in
noncomputable def stepRaw {m a : Nat} (c : Fin m → Fin a → Nat) (e z t s E b1 b2 cap : Nat)
    (u1 u2 : Fin m) (tr : Fin (t + 1) × Fin cap → Option (Fin a)) (r : Nat)
    (Qused r1 r2 zused : Nat) (done : Bool) (qs : Fin (t + 1) → Nat × Nat) : Nat × Nat × Bool :=
  if done then (0, 0, true)
  else if b1 + b2 - 1 ≤ r1 + r2 then
    let surv : (Fin m → Fin a) → Prop := fun x =>
      pastC c x + (Finset.univ.filter (fun j : Fin (t + 1) × Fin cap => j.1.val < r ∧ (tr j).isSome ∧
        ∃ i, mkRound u1 u2 (qs j.1).1 (qs j.1).2 j.2 = some i ∧ tr j ≠ some (x i))).card ≤ e
    if ∃ x y, surv x ∧ surv y ∧ x u1 ≠ y u1 then (cap - Qused, 0, true)
    else (0, cap - Qused, true)
  else if E + (z - zused) ≤ s then
    ((b1 + E + (z - zused)) - r1, (b2 + E + (z - zused)) - r2, true)
  else
    ((b1 + s) - r1, (b2 + s) - r2, false)

open Classical in
lemma stepRaw_congr {m a : Nat} (c : Fin m → Fin a → Nat) (e z t s E b1 b2 cap : Nat)
    (u1 u2 : Fin m) (s1 s2 : Fin (t + 1) × Fin cap → Option (Fin a)) (r : Nat)
    (Qused r1 r2 zused : Nat) (done : Bool) (qs : Fin (t + 1) → Nat × Nat)
    (hagree : ∀ j : Fin (t + 1) × Fin cap, j.1.val < r → s1 j = s2 j) :
    stepRaw c e z t s E b1 b2 cap u1 u2 s1 r Qused r1 r2 zused done qs =
    stepRaw c e z t s E b1 b2 cap u1 u2 s2 r Qused r1 r2 zused done qs := by
  unfold stepRaw
  have hsurv : ∀ x : Fin m → Fin a,
      (Finset.univ.filter (fun j : Fin (t + 1) × Fin cap => j.1.val < r ∧ (s1 j).isSome ∧
        ∃ i, mkRound u1 u2 (qs j.1).1 (qs j.1).2 j.2 = some i ∧ s1 j ≠ some (x i))) =
      (Finset.univ.filter (fun j : Fin (t + 1) × Fin cap => j.1.val < r ∧ (s2 j).isSome ∧
        ∃ i, mkRound u1 u2 (qs j.1).1 (qs j.1).2 j.2 = some i ∧ s2 j ≠ some (x i))) := by
    intro x; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hlt, h⟩ <;> exact ⟨hlt, by rw [hagree j hlt] at *; exact h⟩
  simp only [hsurv]

def applyStep {a t cap : Nat} (tr : Fin (t + 1) × Fin cap → Option (Fin a))
    (rf : Fin (t + 1)) (Qused r1 r2 zused : Nat) (qs : Fin (t + 1) → Nat × Nat)
    (raw : Nat × Nat × Bool) : Nat × Nat × Nat × Nat × Bool × (Fin (t + 1) → Nat × Nat) :=
  let q1 := min raw.1 (cap - Qused)
  let q2 := min raw.2.1 (cap - Qused - q1)
  let dr1 := (Finset.univ.filter (fun k : Fin cap => k.val < q1 ∧ (tr (rf, k)).isSome)).card
  let dr2 := (Finset.univ.filter (fun k : Fin cap => q1 ≤ k.val ∧ k.val < q1 + q2 ∧ (tr (rf, k)).isSome)).card
  let dz := (Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2 ∧ (tr (rf, k)).isNone)).card
  (Qused + q1 + q2, r1 + dr1, r2 + dr2, zused + dz, raw.2.2, Function.update qs rf (q1, q2))

lemma applyStep_congr {a t cap : Nat} (s1 s2 : Fin (t + 1) × Fin cap → Option (Fin a))
    (rf : Fin (t + 1)) (Qused r1 r2 zused : Nat) (qs : Fin (t + 1) → Nat × Nat)
    (raw : Nat × Nat × Bool)
    (hagree : ∀ k : Fin cap, s1 (rf, k) = s2 (rf, k)) :
    applyStep s1 rf Qused r1 r2 zused qs raw = applyStep s2 rf Qused r1 r2 zused qs raw := by
  unfold applyStep
  simp only [hagree]

lemma applyStep_props {a t cap : Nat} (tr : Fin (t + 1) × Fin cap → Option (Fin a))
    (rf : Fin (t + 1)) (Qused r1 r2 zused : Nat) (qs : Fin (t + 1) → Nat × Nat)
    (raw : Nat × Nat × Bool) :
    let st' := applyStep tr rf Qused r1 r2 zused qs raw
    let q1 := (st'.2.2.2.2.2 rf).1
    let q2 := (st'.2.2.2.2.2 rf).2
    q1 = min raw.1 (cap - Qused) ∧
    q2 = min raw.2.1 (cap - Qused - q1) ∧
    q1 + q2 ≤ cap - Qused ∧
    st'.1 = Qused + q1 + q2 ∧
    st'.2.1 = r1 + (Finset.univ.filter (fun k : Fin cap => k.val < q1 ∧ (tr (rf, k)).isSome)).card ∧
    st'.2.2.1 = r2 + (Finset.univ.filter (fun k : Fin cap => q1 ≤ k.val ∧ k.val < q1 + q2 ∧ (tr (rf, k)).isSome)).card ∧
    st'.2.2.2.1 = zused + (Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2 ∧ (tr (rf, k)).isNone)).card ∧
    st'.2.2.2.2.1 = raw.2.2 ∧
    (∀ j : Fin (t + 1), j ≠ rf → st'.2.2.2.2.2 j = qs j) := by
  dsimp only [applyStep]
  simp only [Function.update_self]
  refine ⟨trivial, trivial, by omega, trivial, trivial, trivial, trivial, trivial, fun j hne => Function.update_of_ne hne _ _⟩

open Classical in
noncomputable def runState {m a : Nat} (c : Fin m → Fin a → Nat) (e z t s E b1 b2 cap : Nat)
    (u1 u2 : Fin m) (tr : Fin (t + 1) × Fin cap → Option (Fin a)) :
    Nat → Nat × Nat × Nat × Nat × Bool × (Fin (t + 1) → Nat × Nat)
  | 0 => (0, 0, 0, 0, false, fun _ => (0, 0))
  | r + 1 =>
    let st := runState c e z t s E b1 b2 cap u1 u2 tr r
    if hr : r < t + 1 then
      applyStep tr ⟨r, hr⟩ st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.2
        (stepRaw c e z t s E b1 b2 cap u1 u2 tr r st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2)
    else st

open Classical in
lemma upper_bound {m a e z t s : Nat}
    (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a)
    (htop : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i))
    (he : pastC c top ≤ e)
    (u1 u2 : Fin m) (hu12 : u1 ≠ u2)
    (hU : ∀ i : Fin m, gapC c top runner i ≤ e - pastC c top ↔ i = u1 ∨ i = u2)
    (hcond : z < 2 * t * (s + 1) ∨ (e - pastC c top) + z ≤ 2 * t * (s + 1) + s) :
    solveC c e z (t + 1) ((e - pastC c top + 1 - gapC c top runner u1) +
      (e - pastC c top + 1 - gapC c top runner u2) + (e - pastC c top) + z + s) := by
  set E := e - pastC c top
  set b1 := E + 1 - gapC c top runner u1
  set b2 := E + 1 - gapC c top runner u2
  set cap := b1 + b2 + E + z + s
  have hu1 : gapC c top runner u1 ≤ E := (hU u1).mpr (Or.inl rfl)
  have hu2 : gapC c top runner u2 ≤ E := (hU u2).mpr (Or.inr rfl)
  have hb1 : 1 ≤ b1 := by omega
  have hb2 : 1 ≤ b2 := by omega
  let J := Fin (t + 1) × Fin cap
  let T := J → Option (Fin a)
  let state := runState c e z t s E b1 b2 cap u1 u2
  have hstate_zero : ∀ tr : T, state tr 0 = (0, 0, 0, 0, false, fun _ => (0, 0)) := fun _ => rfl
  have hstate_succ : ∀ (tr : T) (r : Nat), state tr (r + 1) =
      let st := state tr r
      if hr : r < t + 1 then
        applyStep tr ⟨r, hr⟩ st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.2
          (stepRaw c e z t s E b1 b2 cap u1 u2 tr r st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2)
      else st := fun _ _ => rfl
  let qsOf (tr : T) (r : Fin (t + 1)) : Nat × Nat := (state tr (r.val + 1)).2.2.2.2.2 r
  let f : J → T → Option (Fin m) := fun j tr => mkRound u1 u2 (qsOf tr j.1).1 (qsOf tr j.1).2 j.2
  have hstate_dep : ∀ (r : Nat) (s1 s2 : T),
      (∀ h : J, h.1.val < r → s1 h = s2 h) →
      state s1 r = state s2 r := by
    intro r
    induction r with
    | zero => intro _ _ _; rfl
    | succ r ih =>
      intro s1 s2 hagree
      have hprev := ih s1 s2 (fun h hh => hagree h (by omega))
      rw [hstate_succ s1 r, hstate_succ s2 r]
      dsimp only
      rw [hprev]
      split_ifs with hr
      · rw [stepRaw_congr c e z t s E b1 b2 cap u1 u2 s1 s2 r _ _ _ _ _ _ (fun j hj => hagree j (by omega))]
        exact applyStep_congr s1 s2 ⟨r, hr⟩ _ _ _ _ _ _ (fun k => hagree (⟨r, hr⟩, k) (by dsimp only; omega))
      · rfl
  have hqs_stable : ∀ (tr : T) (r : Nat) (j : Fin (t + 1)),
      j.val < r → (state tr r).2.2.2.2.2 j = qsOf tr j := by
    intro tr r
    induction r with
    | zero => intro j hj; omega
    | succ r ih =>
      intro j hj
      by_cases hje : j.val = r
      · dsimp only [qsOf]; rw [hje]
      · have hjlt : j.val < r := by omega
        rw [← ih j hjlt, hstate_succ tr r]
        dsimp only
        split_ifs with hr
        · have hne : j ≠ ⟨r, hr⟩ := fun heq => hje (congrArg Fin.val heq)
          exact (applyStep_props tr ⟨r, hr⟩ _ _ _ _ _ _).2.2.2.2.2.2.2.2 j hne
        · rfl
  have hqs_dep : ∀ (j : Fin (t + 1)) (s1 s2 : T),
      (∀ h : J, h.1 < j → s1 h = s2 h) → qsOf s1 j = qsOf s2 j := by
    intro j s1 s2 hagree
    dsimp only [qsOf]
    rw [hstate_succ s1 j.val, hstate_succ s2 j.val]
    dsimp only
    have hjlt : j.val < t + 1 := j.isLt
    have hprev := hstate_dep j.val s1 s2 (fun h hh => hagree h hh)
    rw [hprev]
    simp only [hjlt, dite_true]
    rw [stepRaw_congr c e z t s E b1 b2 cap u1 u2 s1 s2 j.val _ _ _ _ _ _ (fun h hh => hagree h hh)]
    have hjeq : (⟨j.val, hjlt⟩ : Fin (t + 1)) = j := Fin.ext rfl
    rw [hjeq]
    have hp1 := applyStep_props s1 j (state s2 j.val).1 (state s2 j.val).2.1 (state s2 j.val).2.2.1
      (state s2 j.val).2.2.2.1 (state s2 j.val).2.2.2.2.2
      (stepRaw c e z t s E b1 b2 cap u1 u2 s2 j.val (state s2 j.val).1 (state s2 j.val).2.1
        (state s2 j.val).2.2.1 (state s2 j.val).2.2.2.1 (state s2 j.val).2.2.2.2.1 (state s2 j.val).2.2.2.2.2)
    have hp2 := applyStep_props s2 j (state s2 j.val).1 (state s2 j.val).2.1 (state s2 j.val).2.2.1
      (state s2 j.val).2.2.2.1 (state s2 j.val).2.2.2.2.2
      (stepRaw c e z t s E b1 b2 cap u1 u2 s2 j.val (state s2 j.val).1 (state s2 j.val).2.1
        (state s2 j.val).2.2.1 (state s2 j.val).2.2.2.1 (state s2 j.val).2.2.2.2.1 (state s2 j.val).2.2.2.2.2)
    exact Prod.ext (hp1.1.trans hp2.1.symm) (hp1.2.1.trans (by rw [hp1.1, ← hp2.1]; exact hp2.2.1.symm))
  have hnonant : ∀ j : J, ∀ s1 s2 : T, (∀ h : J, h.1 < j.1 → s1 h = s2 h) → f j s1 = f j s2 := by
    intro j s1 s2 hagree
    dsimp only [f]
    rw [hqs_dep j.1 s1 s2 hagree]
  have hstate_inv : ∀ (tr : T) (r : Nat), r ≤ t + 1 →
      let st := state tr r
      st.1 ≤ cap ∧
      st.1 = (Finset.univ.filter (fun j : J => j.1.val < r ∧ (f j tr).isSome)).card ∧
      st.2.1 = (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr = some u1 ∧ (tr j).isSome)).card ∧
      st.2.2.1 = (Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr = some u2 ∧ (tr j).isSome)).card ∧
      st.2.2.2.1 = (Finset.univ.filter (fun j : J => j.1.val < r ∧ (f j tr).isSome ∧ (tr j).isNone)).card ∧
      st.1 = st.2.1 + st.2.2.1 + st.2.2.2.1 := by
    intro tr r
    induction r with
    | zero =>
      intro _
      simp only [hstate_zero]
      refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_, trivial⟩ <;> simp
    | succ r ih =>
      intro hr
      obtain ⟨hcap0, hQ0, hr10, hr20, hz0, hsum0⟩ := ih (by omega)
      have hrlt : r < t + 1 := by omega
      let rf : Fin (t + 1) := ⟨r, hrlt⟩
      set q1 := (qsOf tr rf).1
      set q2 := (qsOf tr rf).2
      have hst_eq : (state tr (r + 1)).1 = (state tr r).1 + q1 + q2 ∧
          q1 + q2 ≤ cap - (state tr r).1 ∧
          (state tr (r + 1)).2.1 = (state tr r).2.1 +
            (Finset.univ.filter (fun k : Fin cap => k.val < q1 ∧ (tr (rf, k)).isSome)).card ∧
          (state tr (r + 1)).2.2.1 = (state tr r).2.2.1 +
            (Finset.univ.filter (fun k : Fin cap => q1 ≤ k.val ∧ k.val < q1 + q2 ∧ (tr (rf, k)).isSome)).card ∧
          (state tr (r + 1)).2.2.2.1 = (state tr r).2.2.2.1 +
            (Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2 ∧ (tr (rf, k)).isNone)).card := by
        have hstep : state tr (r + 1) = applyStep tr rf (state tr r).1 (state tr r).2.1 (state tr r).2.2.1
            (state tr r).2.2.2.1 (state tr r).2.2.2.2.2
            (stepRaw c e z t s E b1 b2 cap u1 u2 tr r (state tr r).1 (state tr r).2.1
              (state tr r).2.2.1 (state tr r).2.2.2.1 (state tr r).2.2.2.2.1 (state tr r).2.2.2.2.2) := by
          rw [hstate_succ tr r]; simp only [hrlt, dite_true]; rfl
        have hp := applyStep_props tr rf (state tr r).1 (state tr r).2.1 (state tr r).2.2.1
          (state tr r).2.2.2.1 (state tr r).2.2.2.2.2
          (stepRaw c e z t s E b1 b2 cap u1 u2 tr r (state tr r).1 (state tr r).2.1
            (state tr r).2.2.1 (state tr r).2.2.2.1 (state tr r).2.2.2.2.1 (state tr r).2.2.2.2.2)
        have hq1 : q1 = ((applyStep tr rf (state tr r).1 (state tr r).2.1 (state tr r).2.2.1
            (state tr r).2.2.2.1 (state tr r).2.2.2.2.2
            (stepRaw c e z t s E b1 b2 cap u1 u2 tr r (state tr r).1 (state tr r).2.1
              (state tr r).2.2.1 (state tr r).2.2.2.1 (state tr r).2.2.2.2.1 (state tr r).2.2.2.2.2)).2.2.2.2.2 rf).1 := by
          dsimp only [q1, qsOf, rf]; rw [hstep]
        have hq2 : q2 = ((applyStep tr rf (state tr r).1 (state tr r).2.1 (state tr r).2.2.1
            (state tr r).2.2.2.1 (state tr r).2.2.2.2.2
            (stepRaw c e z t s E b1 b2 cap u1 u2 tr r (state tr r).1 (state tr r).2.1
              (state tr r).2.2.1 (state tr r).2.2.2.1 (state tr r).2.2.2.2.1 (state tr r).2.2.2.2.2)).2.2.2.2.2 rf).2 := by
          dsimp only [q2, qsOf, rf]; rw [hstep]
        rw [hstep, hq1, hq2]
        exact ⟨hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
      have hsplit_r : ∀ (P : J → Prop) [DecidablePred P],
          (Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ P j)).card =
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ P j)).card +
          (Finset.univ.filter (fun k : Fin cap => P (rf, k))).card := by
        intro P _
        have hun : Finset.univ.filter (fun j : J => j.1.val < r + 1 ∧ P j) =
            Finset.univ.filter (fun j : J => j.1.val < r ∧ P j) ∪
            (Finset.univ.filter (fun k : Fin cap => P (rf, k))).image (fun k => (rf, k)) := by
          ext ⟨r', k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hlt, hP⟩
            by_cases h : r'.val < r
            · left; exact ⟨h, hP⟩
            · right; have hr' : r' = rf := Fin.ext (by dsimp only [rf]; omega); subst hr'; exact ⟨k, hP, rfl⟩
          · rintro (⟨hlt, hP⟩ | ⟨k', hP, heq⟩)
            · exact ⟨by omega, hP⟩
            · cases heq; exact ⟨by dsimp only [rf]; omega, hP⟩
        have hdisj : Disjoint (Finset.univ.filter (fun j : J => j.1.val < r ∧ P j))
            ((Finset.univ.filter (fun k : Fin cap => P (rf, k))).image (fun k => (rf, k))) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have hlt := (Finset.mem_filter.mp h1).2.1
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2; dsimp only [rf] at hlt; omega
        rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective]
        intro k1 k2 h; exact congrArg Prod.snd h
      have hq_le : q1 + q2 ≤ cap := by omega
      have hcard_lt : ∀ n ≤ cap, (Finset.univ.filter (fun k : Fin cap => k.val < n)).card = n := by
        intro n hn
        have hbij : (Finset.univ.filter (fun k : Fin cap => k.val < n)).card = (Finset.range n).card := by
          apply Finset.card_bij (fun k _ => k.val)
          · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          · intro k1 _ k2 _ h; exact Fin.ext h
          · intro v hv; exact ⟨⟨v, by have := Finset.mem_range.mp hv; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hv⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hsum_dr : (Finset.univ.filter (fun k : Fin cap => k.val < q1 ∧ (tr (rf, k)).isSome)).card +
          (Finset.univ.filter (fun k : Fin cap => q1 ≤ k.val ∧ k.val < q1 + q2 ∧ (tr (rf, k)).isSome)).card +
          (Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2 ∧ (tr (rf, k)).isNone)).card = q1 + q2 := by
        have hd1 : Disjoint (Finset.univ.filter (fun k : Fin cap => k.val < q1 ∧ (tr (rf, k)).isSome))
            (Finset.univ.filter (fun k : Fin cap => q1 ≤ k.val ∧ k.val < q1 + q2 ∧ (tr (rf, k)).isSome)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
        have hu1' : Finset.univ.filter (fun k : Fin cap => k.val < q1 ∧ (tr (rf, k)).isSome) ∪
            Finset.univ.filter (fun k : Fin cap => q1 ≤ k.val ∧ k.val < q1 + q2 ∧ (tr (rf, k)).isSome) =
            Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2 ∧ (tr (rf, k)).isSome) := by
          ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩; by_cases h : k.val < q1
            · left; exact ⟨h, h2⟩
            · right; exact ⟨by omega, h1, h2⟩
        have hd2 : Disjoint (Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2 ∧ (tr (rf, k)).isSome))
            (Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2 ∧ (tr (rf, k)).isNone)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have a1 := (Finset.mem_filter.mp h1).2.2; have a2 := (Finset.mem_filter.mp h2).2.2
          cases htr : tr (rf, k) <;> rw [htr] at a1 a2 <;> simp at a1 a2
        have hu2' : Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2 ∧ (tr (rf, k)).isSome) ∪
            Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2 ∧ (tr (rf, k)).isNone) =
            Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2) := by
          ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases tr (rf, k) <;> simp
        rw [← Finset.card_union_of_disjoint hd1, hu1', ← Finset.card_union_of_disjoint hd2, hu2', hcard_lt (q1 + q2) hq_le]
      refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hsplit_r, ← hQ0, hst_eq.1]
        have hrf : Finset.univ.filter (fun k : Fin cap => (f (rf, k) tr).isSome) =
            Finset.univ.filter (fun k : Fin cap => k.val < q1 + q2) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, mkRound, q1, q2]
          split_ifs <;> simp <;> omega
        rw [hrf, hcard_lt (q1 + q2) hq_le]; omega
      · rw [hsplit_r, ← hr10, hst_eq.2.2.1]
        congr 1; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, mkRound, q1]
        split_ifs with h1 h2
        · simp [h1]
        · simp [h1, hu12.symm]
        · simp [h1]
      · rw [hsplit_r, ← hr20, hst_eq.2.2.2.1]
        congr 1; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, mkRound, q1, q2]
        split_ifs with h1 h2
        · simp [h1, hu12]
        · have : (qsOf tr rf).1 ≤ k.val := by omega
          simp [this, h2]
        · simp [h2]
      · rw [hsplit_r, ← hz0, hst_eq.2.2.2.2]
        congr 1; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, mkRound, q1, q2]
        split_ifs with h1 h2
        · have : k.val < (qsOf tr rf).1 + (qsOf tr rf).2 := by omega
          simp [this]
        · simp [h2]
        · simp [h2]
  have hcap_ok : ∀ tr : T, ((Finset.univ : Finset J).filter (fun j => (f j tr).isSome)).card ≤ cap := by
    intro tr
    obtain ⟨h1, h2, _⟩ := hstate_inv tr (t + 1) (le_refl _)
    have heq : Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ (f j tr).isSome) =
        Finset.univ.filter (fun j : J => (f j tr).isSome) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.1.isLt, true_and]
    rw [← heq, ← h2]
    exact h1
  let Valid (x : Fin m → Fin a) (tr : T) : Prop :=
    (∀ j, f j tr = none → tr j = none) ∧
    ((Finset.univ : Finset J).filter (fun j => (f j tr).isSome ∧ (tr j).isNone)).card ≤ z ∧
    pastC c x + ((Finset.univ : Finset J).filter (fun j => (tr j).isSome ∧
      ∃ i, f j tr = some i ∧ tr j ≠ some (x i))).card ≤ e
  have huniq : ∀ x y : Fin m → Fin a, ∀ tr : T, Valid x tr → Valid y tr → x = y := by
    intro x y tr hx hy
    have hnotU : ∀ i : Fin m, i ≠ u1 → i ≠ u2 → x i = top i ∧ y i = top i := by
      intro i h1 h2
      have hgt : E < gapC c top runner i := by
        by_contra hle; exact ((hU i).mp (by omega)).elim h1 h2
      exact ⟨eq_top_of_gt_E c top runner htop he (by omega) hgt,
             eq_top_of_gt_E c top runner htop he (by omega) hgt⟩
    have herr_lower : ∀ (r : Nat) (hr : r ≤ t + 1),
        let r1 := (state tr r).2.1
        let r2 := (state tr r).2.2.1
        (x u1 ≠ y u1 → r1 ≤ (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
            ∃ i, f j tr = some i ∧ tr j ≠ some (x i))).card +
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
            ∃ i, f j tr = some i ∧ tr j ≠ some (y i))).card) ∧
        (x u2 ≠ y u2 → r2 ≤ (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
            ∃ i, f j tr = some i ∧ tr j ≠ some (x i))).card +
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
            ∃ i, f j tr = some i ∧ tr j ≠ some (y i))).card) ∧
        (x u1 ≠ y u1 → x u2 ≠ y u2 → r1 + r2 ≤ (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
            ∃ i, f j tr = some i ∧ tr j ≠ some (x i))).card +
          (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
            ∃ i, f j tr = some i ∧ tr j ≠ some (y i))).card) := by
      intro r hr
      obtain ⟨_, _, hr1, hr2, _, _⟩ := hstate_inv tr r hr
      let Ex := Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
        ∃ i, f j tr = some i ∧ tr j ≠ some (x i))
      let Ey := Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
        ∃ i, f j tr = some i ∧ tr j ≠ some (y i))
      let A1 := Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr = some u1 ∧ (tr j).isSome)
      let A2 := Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr = some u2 ∧ (tr j).isSome)
      have hA1 : x u1 ≠ y u1 → A1 ⊆ Ex ∪ Ey := by
        intro hne j hj
        obtain ⟨hlt, hfj, hs⟩ := (Finset.mem_filter.mp hj).2
        by_cases hxj : tr j = some (x u1)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hs, u1, hfj,
            fun hyj => hne (Option.some.inj (hxj.symm.trans hyj))⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hs, u1, hfj, hxj⟩))
      have hA2 : x u2 ≠ y u2 → A2 ⊆ Ex ∪ Ey := by
        intro hne j hj
        obtain ⟨hlt, hfj, hs⟩ := (Finset.mem_filter.mp hj).2
        by_cases hxj : tr j = some (x u2)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hs, u2, hfj,
            fun hyj => hne (Option.some.inj (hxj.symm.trans hyj))⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hs, u2, hfj, hxj⟩))
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact hu12 (Option.some.inj ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1))
      refine ⟨?_, ?_, ?_⟩
      · intro h1; rw [hr1]
        exact (Finset.card_le_card (hA1 h1)).trans (Finset.card_union_le Ex Ey)
      · intro h2; rw [hr2]
        exact (Finset.card_le_card (hA2 h2)).trans (Finset.card_union_le Ex Ey)
      · intro h1 h2; rw [hr1, hr2, ← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_card (Finset.union_subset (hA1 h1) (hA2 h2))).trans (Finset.card_union_le Ex Ey)
    have hno_both : ∀ (r : Nat) (hr : r ≤ t + 1) (w1 w2 : Fin m → Fin a),
        pastC c w1 + (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
          ∃ i, f j tr = some i ∧ tr j ≠ some (w1 i))).card ≤ e →
        pastC c w2 + (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
          ∃ i, f j tr = some i ∧ tr j ≠ some (w2 i))).card ≤ e →
        b1 + b2 - 1 ≤ (state tr r).2.1 + (state tr r).2.2.1 →
        w1 u1 = w2 u1 ∨ w1 u2 = w2 u2 := by
      intro r hr w1 w2 hw1 hw2 hsum
      by_contra hboth
      have hne1 : w1 u1 ≠ w2 u1 := fun h => hboth (Or.inl h)
      have hne2 : w1 u2 ≠ w2 u2 := fun h => hboth (Or.inr h)
      obtain ⟨_, _, hr1, hr2, _, _⟩ := hstate_inv tr r hr
      let E1 := Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
        ∃ i, f j tr = some i ∧ tr j ≠ some (w1 i))
      let E2 := Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
        ∃ i, f j tr = some i ∧ tr j ≠ some (w2 i))
      let A1 := Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr = some u1 ∧ (tr j).isSome)
      let A2 := Finset.univ.filter (fun j : J => j.1.val < r ∧ f j tr = some u2 ∧ (tr j).isSome)
      have hsub1 : A1 ⊆ E1 ∪ E2 := by
        intro j hj; obtain ⟨hlt, hfj, hs⟩ := (Finset.mem_filter.mp hj).2
        by_cases hw : tr j = some (w1 u1)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hs, u1, hfj,
            fun h2 => hne1 (Option.some.inj (hw.symm.trans h2))⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hs, u1, hfj, hw⟩))
      have hsub2 : A2 ⊆ E1 ∪ E2 := by
        intro j hj; obtain ⟨hlt, hfj, hs⟩ := (Finset.mem_filter.mp hj).2
        by_cases hw : tr j = some (w1 u2)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hs, u2, hfj,
            fun h2 => hne2 (Option.some.inj (hw.symm.trans h2))⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hs, u2, hfj, hw⟩))
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact hu12 (Option.some.inj ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1))
      have hle_err : (state tr r).2.1 + (state tr r).2.2.1 ≤ E1.card + E2.card := by
        rw [hr1, hr2, ← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_card (Finset.union_subset hsub1 hsub2)).trans (Finset.card_union_le E1 E2)
      change pastC c w1 + E1.card ≤ e at hw1
      change pastC c w2 + E2.card ≤ e at hw2
      have hp := (pastC_two_words c top runner htop u1 u2 hu12 w1 w2).2 hne1 hne2
      omega
    have hprog : ∀ r : Nat, r ≤ t + 1 →
        let st := state tr r
        (st.2.2.2.2.1 = false ∧ st.2.1 ≤ b1 + s ∧ st.2.2.1 ≤ b2 + s ∧
          (st.2.1 + st.2.2.1 < b1 + b2 - 1 → 2 * r * (s + 1) ≤ st.2.2.2.1)) ∨
        (st.2.2.2.2.1 = true ∧
          ((b1 + E ≤ (state tr (t + 1)).2.1 ∧ b2 + E ≤ (state tr (t + 1)).2.2.1) ∨
           (b1 + E ≤ (state tr (t + 1)).2.1 ∧ x u2 = y u2) ∨
           (b2 + E ≤ (state tr (t + 1)).2.2.1 ∧ x u1 = y u1))) := by
      have hz_tot : (state tr (t + 1)).2.2.2.1 ≤ z := by
        obtain ⟨_, _, _, _, hz, _⟩ := hstate_inv tr (t + 1) (le_refl _)
        rw [hz]
        have heq : Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ (f j tr).isSome ∧ (tr j).isNone) =
            Finset.univ.filter (fun j : J => (f j tr).isSome ∧ (tr j).isNone) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.1.isLt, true_and]
        rw [heq]; exact hx.2.1
      have hz_mono : ∀ r1 r2, r1 ≤ r2 → r2 ≤ t + 1 → (state tr r1).2.2.2.1 ≤ (state tr r2).2.2.2.1 := by
        intro r1 r2 h12 h2
        obtain ⟨_, _, _, _, hz1', _⟩ := hstate_inv tr r1 (by omega)
        obtain ⟨_, _, _, _, hz2', _⟩ := hstate_inv tr r2 h2
        rw [hz1', hz2']
        apply Finset.card_le_card; intro j hj
        obtain ⟨hlt, hrest⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, hrest⟩
      have hr1_mono : ∀ r1 r2, r1 ≤ r2 → r2 ≤ t + 1 → (state tr r1).2.1 ≤ (state tr r2).2.1 := by
        intro r1 r2 h12 h2
        obtain ⟨_, _, hr1', _, _, _⟩ := hstate_inv tr r1 (by omega)
        obtain ⟨_, _, hr2', _, _, _⟩ := hstate_inv tr r2 h2
        rw [hr1', hr2']
        apply Finset.card_le_card; intro j hj
        obtain ⟨hlt, hrest⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, hrest⟩
      have hr2_mono : ∀ r1 r2, r1 ≤ r2 → r2 ≤ t + 1 → (state tr r1).2.2.1 ≤ (state tr r2).2.2.1 := by
        intro r1 r2 h12 h2
        obtain ⟨_, _, _, hr1', _, _⟩ := hstate_inv tr r1 (by omega)
        obtain ⟨_, _, _, hr2', _, _⟩ := hstate_inv tr r2 h2
        rw [hr1', hr2']
        apply Finset.card_le_card; intro j hj
        obtain ⟨hlt, hrest⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, hrest⟩
      intro r
      induction r with
      | zero =>
        intro _
        left; simp only [hstate_zero]; refine ⟨trivial, by omega, by omega, fun _ => by simp⟩
      | succ r ih =>
        intro hr
        have hrlt : r < t + 1 := by omega
        let rf : Fin (t + 1) := ⟨r, hrlt⟩
        obtain ⟨hcap0, _, _, _, _, hsum0⟩ := hstate_inv tr r (by omega)
        obtain ⟨hcap1, _, _, _, _, hsum1⟩ := hstate_inv tr (r + 1) hr
        have hz0_le : (state tr r).2.2.2.1 ≤ z := (hz_mono r (t + 1) (by omega) (le_refl _)).trans hz_tot
        have hz1_le : (state tr (r + 1)).2.2.2.1 ≤ z := (hz_mono (r + 1) (t + 1) hr (le_refl _)).trans hz_tot
        rcases ih (by omega) with ⟨hd0, hr1_le, hr2_le, hz_prev⟩ | ⟨hd0, hwin⟩
        · have hstep_eq : state tr (r + 1) =
              applyStep tr rf (state tr r).1 (state tr r).2.1 (state tr r).2.2.1
                (state tr r).2.2.2.1 (state tr r).2.2.2.2.2
                (stepRaw c e z t s E b1 b2 cap u1 u2 tr r (state tr r).1 (state tr r).2.1
                  (state tr r).2.2.1 (state tr r).2.2.2.1 (state tr r).2.2.2.2.1 (state tr r).2.2.2.2.2) := by
            rw [hstate_succ tr r]; simp only [hrlt, dite_true]; rfl
          have hsurv_eq : ∀ w : Fin m → Fin a,
              (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
                ∃ i, mkRound u1 u2 ((state tr r).2.2.2.2.2 j.1).1 ((state tr r).2.2.2.2.2 j.1).2 j.2 = some i ∧ tr j ≠ some (w i))) =
              (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
                ∃ i, f j tr = some i ∧ tr j ≠ some (w i))) := by
            intro w; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hs, i, hmk, hne⟩
              rw [hqs_stable tr r j.1 hlt] at hmk
              exact ⟨hlt, hs, i, hmk, hne⟩
            · rintro ⟨hlt, hs, i, hmk, hne⟩
              refine ⟨hlt, hs, i, ?_, hne⟩
              rwa [hqs_stable tr r j.1 hlt]
          have hxy_surv :
              pastC c x + (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
                ∃ i, f j tr = some i ∧ tr j ≠ some (x i))).card ≤ e ∧
              pastC c y + (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
                ∃ i, f j tr = some i ∧ tr j ≠ some (y i))).card ≤ e := by
            have hle_x : (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
                ∃ i, f j tr = some i ∧ tr j ≠ some (x i))).card ≤
                (Finset.univ.filter (fun j : J => (tr j).isSome ∧ ∃ i, f j tr = some i ∧ tr j ≠ some (x i))).card :=
              Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩)
            have hle_y : (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
                ∃ i, f j tr = some i ∧ tr j ≠ some (y i))).card ≤
                (Finset.univ.filter (fun j : J => (tr j).isSome ∧ ∃ i, f j tr = some i ∧ tr j ≠ some (y i))).card :=
              Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩)
            exact ⟨by have := hx.2.2; omega, by have := hy.2.2; omega⟩
          by_cases hsep : b1 + b2 - 1 ≤ (state tr r).2.1 + (state tr r).2.2.1
          · right
            by_cases hex1 : ∃ w1 w2,
                (pastC c w1 + (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
                  ∃ i, f j tr = some i ∧ tr j ≠ some (w1 i))).card ≤ e) ∧
                (pastC c w2 + (Finset.univ.filter (fun j : J => j.1.val < r ∧ (tr j).isSome ∧
                  ∃ i, f j tr = some i ∧ tr j ≠ some (w2 i))).card ≤ e) ∧
                w1 u1 ≠ w2 u1
            · have hxy2 : x u2 = y u2 := by
                obtain ⟨w1, w2, hw1, hw2, hne⟩ := hex1
                by_contra hne2
                have h1 := hno_both r (by omega) w1 w2 hw1 hw2 hsep
                have hw12 : w1 u2 = w2 u2 := h1.resolve_left hne
                have hx1 := hno_both r (by omega) x w1 hxy_surv.1 hw1 hsep
                have hx2 := hno_both r (by omega) x w2 hxy_surv.1 hw2 hsep
                have hy1 := hno_both r (by omega) y w1 hxy_surv.2 hw1 hsep
                have hy2 := hno_both r (by omega) y w2 hxy_surv.2 hw2 hsep
                by_cases hxw : x u2 = w1 u2
                · have hyw : y u2 ≠ w1 u2 := fun h => hne2 (hxw.trans h.symm)
                  have hyw2 : y u2 ≠ w2 u2 := fun h => hyw (h.trans hw12.symm)
                  have e1 := hy1.resolve_right hyw
                  have e2 := hy2.resolve_right hyw2
                  exact hne (e1.symm.trans e2)
                · have hxw2 : x u2 ≠ w2 u2 := fun h => hxw (h.trans hw12.symm)
                  have e1 := hx1.resolve_right hxw
                  have e2 := hx2.resolve_right hxw2
                  exact hne (e1.symm.trans e2)
              have hraw : stepRaw c e z t s E b1 b2 cap u1 u2 tr r (state tr r).1 (state tr r).2.1
                  (state tr r).2.2.1 (state tr r).2.2.2.1 (state tr r).2.2.2.2.1 (state tr r).2.2.2.2.2 =
                  (cap - (state tr r).1, 0, true) := by
                unfold stepRaw
                dsimp only [J] at hsurv_eq hex1
                simp only [hd0, Bool.false_eq_true, ite_false, hsep, ite_true, hsurv_eq, hex1]
              have hvals : (state tr (r + 1)).2.2.2.2.1 = true ∧
                  (state tr (r + 1)).1 = cap ∧
                  (state tr (r + 1)).2.2.1 = (state tr r).2.2.1 := by
                rw [hstep_eq, hraw]
                dsimp only [applyStep]
                simp only [Nat.min_self, Nat.sub_self, Nat.add_zero]
                have hcard0 : (Finset.univ.filter (fun k : Fin cap =>
                    cap - (state tr r).1 ≤ k.val ∧ k.val < cap - (state tr r).1 ∧ (tr (rf, k)).isSome)).card = 0 :=
                  Finset.card_eq_zero.mpr (by ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega)
                exact ⟨trivial, by omega, by rw [hcard0, Nat.add_zero]⟩
              have hr1_ge : b1 + E ≤ (state tr (r + 1)).2.1 := by omega
              exact ⟨hvals.1, Or.inr (Or.inl ⟨hr1_ge.trans (hr1_mono (r + 1) (t + 1) hr (le_refl _)), hxy2⟩)⟩
            · have hxy1 : x u1 = y u1 := by
                by_contra hne1
                exact hex1 ⟨x, y, hxy_surv.1, hxy_surv.2, hne1⟩
              have hraw : stepRaw c e z t s E b1 b2 cap u1 u2 tr r (state tr r).1 (state tr r).2.1
                  (state tr r).2.2.1 (state tr r).2.2.2.1 (state tr r).2.2.2.2.1 (state tr r).2.2.2.2.2 =
                  (0, cap - (state tr r).1, true) := by
                unfold stepRaw
                dsimp only [J] at hsurv_eq hex1
                simp only [hd0, Bool.false_eq_true, ite_false, hsep, ite_true, hsurv_eq, hex1]
              have hvals : (state tr (r + 1)).2.2.2.2.1 = true ∧
                  (state tr (r + 1)).1 = cap ∧
                  (state tr (r + 1)).2.1 = (state tr r).2.1 := by
                rw [hstep_eq, hraw]
                dsimp only [applyStep]
                simp only [Nat.zero_min, Nat.sub_zero, Nat.min_self, Nat.add_zero, Nat.not_lt_zero,
                  false_and, Finset.filter_false, Finset.card_empty]
                exact ⟨trivial, by omega, trivial⟩
              have hr2_ge : b2 + E ≤ (state tr (r + 1)).2.2.1 := by omega
              exact ⟨hvals.1, Or.inr (Or.inr ⟨hr2_ge.trans (hr2_mono (r + 1) (t + 1) hr (le_refl _)), hxy1⟩)⟩
          · by_cases hdir : E + (z - (state tr r).2.2.2.1) ≤ s
            · right
              have hq12_le : ((b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1) +
                  ((b2 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.2.1) ≤ cap - (state tr r).1 := by
                omega
              have hraw : stepRaw c e z t s E b1 b2 cap u1 u2 tr r (state tr r).1 (state tr r).2.1
                  (state tr r).2.2.1 (state tr r).2.2.2.1 (state tr r).2.2.2.2.1 (state tr r).2.2.2.2.2 =
                  ((b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1,
                   (b2 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.2.1, true) := by
                unfold stepRaw
                simp only [hd0, Bool.false_eq_true, ite_false, hsep, hdir, ite_true]
              have hvals : (state tr (r + 1)).2.2.2.2.1 = true ∧
                  (state tr (r + 1)).1 = (state tr r).1 +
                    ((b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1) +
                    ((b2 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.2.1) ∧
                  (state tr (r + 1)).2.1 ≤ (state tr r).2.1 +
                    ((b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1) ∧
                  (state tr (r + 1)).2.2.1 ≤ (state tr r).2.2.1 +
                    ((b2 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.2.1) := by
                rw [hstep_eq, hraw]
                dsimp only [applyStep]
                have hm1 : min ((b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1) (cap - (state tr r).1) =
                    (b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1 := Nat.min_eq_left (by omega)
                have hm2 : min ((b2 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.2.1)
                    (cap - (state tr r).1 - ((b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1)) =
                    (b2 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.2.1 := Nat.min_eq_left (by omega)
                simp only [hm1, hm2]
                refine ⟨trivial, trivial, ?_, ?_⟩
                · have hle : (Finset.univ.filter (fun k : Fin cap =>
                      k.val < (b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1 ∧ (tr (rf, k)).isSome)).card ≤
                      (b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1 := by
                    calc _ ≤ (Finset.univ.filter (fun k : Fin cap =>
                          k.val < (b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1)).card :=
                          Finset.card_le_card (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.1⟩)
                      _ ≤ (Finset.range ((b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1)).card := by
                          have hsub : (Finset.univ.filter (fun k : Fin cap =>
                              k.val < (b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1)).image Fin.val ⊆
                              Finset.range ((b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1) := by
                            intro v hv; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
                            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
                          rw [← Finset.card_image_of_injective _ Fin.val_injective]
                          exact Finset.card_le_card hsub
                      _ = _ := Finset.card_range _
                  omega
                · have hle : (Finset.univ.filter (fun k : Fin cap =>
                      (b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1 ≤ k.val ∧
                      k.val < ((b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1) +
                        ((b2 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.2.1) ∧ (tr (rf, k)).isSome)).card ≤
                      (b2 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.2.1 := by
                    set a0 := (b1 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.1
                    set b0 := (b2 + E + (z - (state tr r).2.2.2.1)) - (state tr r).2.2.1
                    have hsub : (Finset.univ.filter (fun k : Fin cap => a0 ≤ k.val ∧ k.val < a0 + b0 ∧ (tr (rf, k)).isSome)).image
                        (fun k : Fin cap => k.val - a0) ⊆ Finset.range b0 := by
                      intro v hv; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
                      have hk' := (Finset.mem_filter.mp hk).2; exact Finset.mem_range.mpr (by omega)
                    have hinj : Set.InjOn (fun k : Fin cap => k.val - a0)
                        (Finset.univ.filter (fun k : Fin cap => a0 ≤ k.val ∧ k.val < a0 + b0 ∧ (tr (rf, k)).isSome) : Set (Fin cap)) := by
                      intro k1 hk1 k2 hk2 heq
                      dsimp only at heq
                      have h1 := (Finset.mem_filter.mp hk1).2.1
                      have h2 := (Finset.mem_filter.mp hk2).2.1
                      exact Fin.ext (by omega)
                    rw [← Finset.card_image_of_injOn hinj]
                    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
                  omega
              have hr1_ge : b1 + E ≤ (state tr (r + 1)).2.1 := by omega
              have hr2_ge : b2 + E ≤ (state tr (r + 1)).2.2.1 := by omega
              exact ⟨hvals.1, Or.inl ⟨hr1_ge.trans (hr1_mono (r + 1) (t + 1) hr (le_refl _)),
                hr2_ge.trans (hr2_mono (r + 1) (t + 1) hr (le_refl _))⟩⟩
            · left
              have hq12_le : ((b1 + s) - (state tr r).2.1) + ((b2 + s) - (state tr r).2.2.1) ≤ cap - (state tr r).1 := by
                omega
              have hraw : stepRaw c e z t s E b1 b2 cap u1 u2 tr r (state tr r).1 (state tr r).2.1
                  (state tr r).2.2.1 (state tr r).2.2.2.1 (state tr r).2.2.2.2.1 (state tr r).2.2.2.2.2 =
                  ((b1 + s) - (state tr r).2.1, (b2 + s) - (state tr r).2.2.1, false) := by
                unfold stepRaw
                simp only [hd0, Bool.false_eq_true, ite_false, hsep, hdir]
              have hvals : (state tr (r + 1)).2.2.2.2.1 = false ∧
                  (state tr (r + 1)).1 = b1 + b2 + 2 * s + (state tr r).2.2.2.1 ∧
                  (state tr (r + 1)).2.1 ≤ b1 + s ∧
                  (state tr (r + 1)).2.2.1 ≤ b2 + s := by
                rw [hstep_eq, hraw]
                dsimp only [applyStep]
                have hm1 : min ((b1 + s) - (state tr r).2.1) (cap - (state tr r).1) =
                    (b1 + s) - (state tr r).2.1 := Nat.min_eq_left (by omega)
                have hm2 : min ((b2 + s) - (state tr r).2.2.1) (cap - (state tr r).1 - ((b1 + s) - (state tr r).2.1)) =
                    (b2 + s) - (state tr r).2.2.1 := Nat.min_eq_left (by omega)
                simp only [hm1, hm2]
                refine ⟨trivial, by omega, ?_, ?_⟩
                · have hle : (Finset.univ.filter (fun k : Fin cap =>
                      k.val < (b1 + s) - (state tr r).2.1 ∧ (tr (rf, k)).isSome)).card ≤ (b1 + s) - (state tr r).2.1 := by
                    have hsub : (Finset.univ.filter (fun k : Fin cap =>
                        k.val < (b1 + s) - (state tr r).2.1 ∧ (tr (rf, k)).isSome)).image Fin.val ⊆
                        Finset.range ((b1 + s) - (state tr r).2.1) := by
                      intro v hv; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
                      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2.1
                    rw [← Finset.card_image_of_injective _ Fin.val_injective]
                    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
                  omega
                · have hle : (Finset.univ.filter (fun k : Fin cap =>
                      (b1 + s) - (state tr r).2.1 ≤ k.val ∧
                      k.val < ((b1 + s) - (state tr r).2.1) + ((b2 + s) - (state tr r).2.2.1) ∧ (tr (rf, k)).isSome)).card ≤
                      (b2 + s) - (state tr r).2.2.1 := by
                    set a0 := (b1 + s) - (state tr r).2.1
                    set b0 := (b2 + s) - (state tr r).2.2.1
                    have hsub : (Finset.univ.filter (fun k : Fin cap => a0 ≤ k.val ∧ k.val < a0 + b0 ∧ (tr (rf, k)).isSome)).image
                        (fun k : Fin cap => k.val - a0) ⊆ Finset.range b0 := by
                      intro v hv; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
                      have hk' := (Finset.mem_filter.mp hk).2; exact Finset.mem_range.mpr (by omega)
                    have hinj : Set.InjOn (fun k : Fin cap => k.val - a0)
                        (Finset.univ.filter (fun k : Fin cap => a0 ≤ k.val ∧ k.val < a0 + b0 ∧ (tr (rf, k)).isSome) : Set (Fin cap)) := by
                      intro k1 hk1 k2 hk2 heq
                      dsimp only at heq
                      have h1 := (Finset.mem_filter.mp hk1).2.1; have h2 := (Finset.mem_filter.mp hk2).2.1
                      exact Fin.ext (by omega)
                    rw [← Finset.card_image_of_injOn hinj]
                    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
                  omega
              refine ⟨hvals.1, hvals.2.2.1, hvals.2.2.2, fun hstill => ?_⟩
              have hz_prev' := hz_prev (by omega)
              have hmul : 2 * (r + 1) * (s + 1) = 2 * r * (s + 1) + 2 * (s + 1) := by ring
              omega
        · right
          have hd1 : (state tr (r + 1)).2.2.2.2.1 = true := by
            rw [hstate_succ tr r]
            simp only [hrlt, dite_true]
            dsimp only [applyStep]
            unfold stepRaw
            simp only [hd0, ite_true]
          exact ⟨hd1, hwin⟩
    have hfin := hprog (t + 1) (le_refl _)
    have hz_tot : (state tr (t + 1)).2.2.2.1 ≤ z := by
      obtain ⟨_, _, _, _, hz, _⟩ := hstate_inv tr (t + 1) (le_refl _)
      rw [hz]
      have heq : Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ (f j tr).isSome ∧ (tr j).isNone) =
          Finset.univ.filter (fun j : J => (f j tr).isSome ∧ (tr j).isNone) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.1.isLt, true_and]
      rw [heq]; exact hx.2.1
    have hwin : (b1 + E ≤ (state tr (t + 1)).2.1 ∧ b2 + E ≤ (state tr (t + 1)).2.2.1) ∨
        (b1 + E ≤ (state tr (t + 1)).2.1 ∧ x u2 = y u2) ∨
        (b2 + E ≤ (state tr (t + 1)).2.2.1 ∧ x u1 = y u1) := by
      rcases hfin with ⟨hd_fin, _, _, hz_fin⟩ | ⟨_, hwin⟩
      · exfalso
        have hlt_t := hprog t (by omega)
        rcases hlt_t with ⟨hdt, _, _, hzt⟩ | ⟨hdt, _⟩
        · have hnot_sep : ¬ (b1 + b2 - 1 ≤ (state tr t).2.1 + (state tr t).2.2.1) := by
            intro hsep
            have : (state tr (t + 1)).2.2.2.2.1 = true := by
              rw [hstate_succ tr t]; simp only [Nat.lt_succ_self, dite_true]
              dsimp only [applyStep]; unfold stepRaw
              simp only [hdt, Bool.false_eq_true, ite_false, hsep, ite_true]
              split_ifs <;> rfl
            rw [this] at hd_fin; exact absurd hd_fin (by decide)
          have hnot_dir : ¬ (E + (z - (state tr t).2.2.2.1) ≤ s) := by
            intro hdir
            have : (state tr (t + 1)).2.2.2.2.1 = true := by
              rw [hstate_succ tr t]; simp only [Nat.lt_succ_self, dite_true]
              dsimp only [applyStep]; unfold stepRaw
              simp only [hdt, Bool.false_eq_true, ite_false, hnot_sep, hdir, ite_true]
            rw [this] at hd_fin; exact absurd hd_fin (by decide)
          have hzt' := hzt (by omega)
          have hzt_le : (state tr t).2.2.2.1 ≤ z := by
            obtain ⟨_, _, _, _, hz1', _⟩ := hstate_inv tr t (by omega)
            obtain ⟨_, _, _, _, hz2', _⟩ := hstate_inv tr (t + 1) (le_refl _)
            have hle : (state tr t).2.2.2.1 ≤ (state tr (t + 1)).2.2.2.1 := by
              rw [hz1', hz2']
              exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr
                ⟨Finset.mem_univ j, by have := (Finset.mem_filter.mp hj).2.1; omega, (Finset.mem_filter.mp hj).2.2⟩)
            omega
          rcases hcond with h1 | h2 <;> omega
        · have : (state tr (t + 1)).2.2.2.2.1 = true := by
            rw [hstate_succ tr t]; simp only [Nat.lt_succ_self, dite_true]
            dsimp only [applyStep]; unfold stepRaw
            simp only [hdt, ite_true]
          rw [this] at hd_fin; exact absurd hd_fin (by decide)
      · exact hwin
    have herr_all := herr_lower (t + 1) (le_refl _)
    have hfilt_eq : ∀ w : Fin m → Fin a,
        (Finset.univ.filter (fun j : J => j.1.val < t + 1 ∧ (tr j).isSome ∧
          ∃ i, f j tr = some i ∧ tr j ≠ some (w i))) =
        (Finset.univ.filter (fun j : J => (tr j).isSome ∧ ∃ i, f j tr = some i ∧ tr j ≠ some (w i))) := by
      intro w; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.1.isLt, true_and]
    rw [hfilt_eq x, hfilt_eq y] at herr_all
    have hxy_u1 : x u1 = y u1 := by
      by_contra hne1
      rcases hwin with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
      · have hle := herr_all.1 hne1
        have hp := (pastC_two_words c top runner htop u1 u2 hu12 x y).1 hne1
        have := hx.2.2; have := hy.2.2; omega
      · have hle := herr_all.1 hne1
        have hp := (pastC_two_words c top runner htop u1 u2 hu12 x y).1 hne1
        have := hx.2.2; have := hy.2.2; omega
      · exact hne1 h1
    have hxy_u2 : x u2 = y u2 := by
      by_contra hne2
      rcases hwin with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h2, _⟩
      · have hle := herr_all.2.1 hne2
        have hp := (pastC_two_words c top runner htop u2 u1 hu12.symm x y).1 hne2
        have := hx.2.2; have := hy.2.2; omega
      · exact hne2 h2
      · have hle := herr_all.2.1 hne2
        have hp := (pastC_two_words c top runner htop u2 u1 hu12.symm x y).1 hne2
        have := hx.2.2; have := hy.2.2; omega
    funext i
    by_cases h1 : i = u1
    · rw [h1]; exact hxy_u1
    · by_cases h2 : i = u2
      · rw [h2]; exact hxy_u2
      · have h := hnotU i h1 h2; exact h.1.trans h.2.symm
  let decode : T → (Fin m → Fin a) := fun tr =>
    if h : ∃ x, Valid x tr then Classical.choose h else top
  refine ⟨f, decode, hnonant, hcap_ok, ?_⟩
  intro x tr h1 h2 h3
  have hv : Valid x tr := ⟨h1, h2, h3⟩
  have hex : ∃ y, Valid y tr := ⟨x, hv⟩
  dsimp only [decode]
  simp only [hex, dite_true]
  exact huniq (Classical.choose hex) x tr (Classical.choose_spec hex) hv

lemma filter_card_eq_dec {α : Type*} {p : α → Prop} (d1 d2 : DecidablePred p) (s : Finset α) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  congr 1; ext z; simp only [Finset.mem_filter]

lemma main_clean (m a e z : Nat) (_hm : 0 < m) (_ha : 2 ≤ a)
    (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a)
    (htop : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i))
    (he : pastC c top ≤ e) (t s : Nat)
    (hU2 : ((Finset.univ : Finset (Fin m)).filter (fun i => gapC c top runner i ≤ e - pastC c top)).card = 2) :
    let U := (Finset.univ : Finset (Fin m)).filter (fun i => gapC c top runner i ≤ e - pastC c top)
    let price := if U.Nonempty then U.sum (fun i => (e - pastC c top) + 1 - gapC c top runner i) + (e - pastC c top) + z else 0
    solveC c e z (t + 1) (price + s) ↔ z < 2 * t * (s + 1) ∨ (e - pastC c top) + z ≤ 2 * t * (s + 1) + s := by
  intro U price
  obtain ⟨u1, u2, hu12, hUeq⟩ := Finset.card_eq_two.mp hU2
  have hUne : U.Nonempty := ⟨u1, by dsimp only [U]; rw [hUeq]; exact Finset.mem_insert_self u1 {u2}⟩
  have hprice_eq : price = (e - pastC c top + 1 - gapC c top runner u1) +
      (e - pastC c top + 1 - gapC c top runner u2) + (e - pastC c top) + z := by
    dsimp only [price]
    simp only [hUne, ite_true]
    dsimp only [U]
    rw [hUeq, Finset.sum_pair hu12]
  have hU_iff : ∀ i : Fin m, gapC c top runner i ≤ e - pastC c top ↔ i = u1 ∨ i = u2 := by
    intro i
    have hmem : i ∈ U ↔ i ∈ ({u1, u2} : Finset (Fin m)) := by dsimp only [U]; rw [hUeq]
    simpa only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] using hmem
  rw [hprice_eq]
  constructor
  · intro hsol
    by_contra hnot
    have hDz : 2 * t * (s + 1) ≤ z := by
      by_contra hlt; exact hnot (Or.inl (by omega))
    have hDE : 2 * t * (s + 1) + s < (e - pastC c top) + z := by
      by_contra hle; exact hnot (Or.inr (by omega))
    exact lower_bound c top runner htop he u1 u2 hu12 ((hU_iff u1).mpr (Or.inl rfl)) ((hU_iff u2).mpr (Or.inr rfl)) hDz hDE hsol
  · exact upper_bound c top runner htop he u1 u2 hu12 hU_iff

lemma ite_eq_dec {α : Type*} {p : Prop} (d1 d2 : Decidable p) (x y : α) :
    @ite α p d1 x y = @ite α p d2 x y := by
  by_cases h : p <;> simp [h]

lemma filter_eq_dec {α : Type*} {p : α → Prop} (d1 d2 : DecidablePred p) (s : Finset α) :
    @Finset.filter α p d1 s = @Finset.filter α p d2 s := by
  ext x; simp only [Finset.mem_filter]

lemma solve_dec_iff {m a : Nat} (c : Fin m → Fin a → Nat) (e z rounds cap : Nat) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     let I := Fin m
     let V := Fin a
     let Word := I → V
     let past := fun x : Word => Finset.univ.sum (fun i : I => Finset.univ.sum (c i) - c i (x i))
     let J := Fin rounds × Fin cap
     let T := J → Option V
     ∃ (f : J → T → Option I) (decode : T → Word),
       (∀ j : J, ∀ s t : T, (∀ h : J, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
       (∀ t : T, ((Finset.univ : Finset J).filter (fun j => (f j t).isSome)).card ≤ cap) ∧
       ∀ x : Word, ∀ t : T, (∀ j, f j t = none → t j = none) →
         ((Finset.univ : Finset J).filter (fun j => (f j t).isSome ∧ (t j).isNone)).card ≤ z →
         past x + ((Finset.univ : Finset J).filter (fun j => (t j).isSome ∧
           ∃ i, f j t = some i ∧ t j ≠ some (x i))).card ≤ e →
         decode t = x) ↔
    solveC c e z rounds cap := by
  dsimp only [solveC, pastC]
  refine exists_congr (fun f => exists_congr (fun decode => and_congr_right (fun _ => and_congr ?_ ?_)))
  · rw [forall_congr']
    intro t
    rw [filter_card_eq_dec (fun _ => Classical.propDecidable _) inferInstance]
  · refine forall_congr' (fun x => forall_congr' (fun t => imp_congr_right (fun _ => ?_)))
    rw [filter_card_eq_dec (fun _ => Classical.propDecidable _) inferInstance,
        filter_card_eq_dec (fun _ => Classical.propDecidable _) inferInstance]

lemma main_bridge (m a e z : Nat) (hm : 0 < m) (ha : 2 ≤ a)
    (c : Fin m → Fin a → Nat) (top runner : Fin m → Fin a)
    (htop : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i))
    (he : pastC c top ≤ e) (t s : Nat)
    (hU2 : (@Finset.filter (Fin m) (fun i => gapC c top runner i ≤ e - pastC c top)
      (fun _ => Classical.propDecidable _) Finset.univ).card = 2) :
    let Ucl := @Finset.filter (Fin m) (fun i => gapC c top runner i ≤ e - pastC c top)
      (fun _ => Classical.propDecidable _) Finset.univ
    let priceCl := @ite Nat Ucl.Nonempty (Classical.propDecidable _)
      (Ucl.sum (fun i => (e - pastC c top) + 1 - gapC c top runner i) + (e - pastC c top) + z) 0
    solveC c e z (t + 1) (priceCl + s) ↔ z < 2 * t * (s + 1) ∨ (e - pastC c top) + z ≤ 2 * t * (s + 1) + s := by
  intro Ucl priceCl
  have hU_eq : Ucl = (Finset.univ : Finset (Fin m)).filter (fun i => gapC c top runner i ≤ e - pastC c top) :=
    filter_eq_dec (fun _ => Classical.propDecidable _) inferInstance Finset.univ
  have hU2' : ((Finset.univ : Finset (Fin m)).filter (fun i => gapC c top runner i ≤ e - pastC c top)).card = 2 := by
    rw [← hU_eq]; exact hU2
  have hprice_eq : priceCl =
      (if ((Finset.univ : Finset (Fin m)).filter (fun i => gapC c top runner i ≤ e - pastC c top)).Nonempty
       then ((Finset.univ : Finset (Fin m)).filter (fun i => gapC c top runner i ≤ e - pastC c top)).sum
         (fun i => (e - pastC c top) + 1 - gapC c top runner i) + (e - pastC c top) + z else 0) := by
    dsimp only [priceCl]
    rw [hU_eq]
    exact ite_eq_dec (Classical.propDecidable _) inferInstance _ _
  rw [hprice_eq]
  exact main_clean m a e z hm ha c top runner htop he t s hU2'

lemma main_core :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ m a e z : Nat, 0 < m → 2 ≤ a →
    let I := Fin m
    let V := Fin a
    let Word := I → V
    ∀ (c : I → V → Nat) (top runner : Word),
    (∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i)) →
    let past := fun x : Word => Finset.univ.sum (fun i : I => Finset.univ.sum (c i) - c i (x i))
    past top ≤ e →
    let E := e-past top
    let gap := fun i => c i (top i)-c i (runner i)
    let solve := fun (rounds cap : Nat) =>
      let J := Fin rounds × Fin cap
      let T := J → Option V
      ∃ (f : J → T → Option I) (decode : T → Word),
        (∀ j : J, ∀ s t : T, (∀ h : J, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
        (∀ t : T, ((Finset.univ : Finset J).filter (fun j => (f j t).isSome)).card ≤ cap) ∧
        ∀ x : Word, ∀ t : T, (∀ j, f j t = none → t j = none) →
          ((Finset.univ : Finset J).filter (fun j => (f j t).isSome ∧ (t j).isNone)).card ≤ z →
          past x + ((Finset.univ : Finset J).filter (fun j => (t j).isSome ∧
            ∃ i, f j t = some i ∧ t j ≠ some (x i))).card ≤ e →
          decode t = x
    let U := (Finset.univ : Finset I).filter (fun i => gap i ≤ E)
    let price := if U.Nonempty then U.sum (fun i => E+1-gap i) + E+z else 0
    ∀ t s : Nat, U.card = 2 →
    let D := 2*t*(s+1)
    solve (t+1) (price+s) ↔ z < D ∨ E+z ≤ D+s := by
  dsimp only
  intro m a e z hm ha c top runner htop he t s hU2
  exact (solve_dec_iff c e z (t + 1) _).trans (main_bridge m a e z hm ha c top runner htop he t s hU2)

end PEqualNP.Outside.L_lib_2139_aux

theorem PEqualNP.Outside.L_lib_2139 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ m a e z : Nat, 0 < m → 2 ≤ a →
    let I := Fin m
    let V := Fin a
    let Word := I → V
    ∀ (c : I → V → Nat) (top runner : Word),
    (∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i)) →
    let past := fun x : Word => Finset.univ.sum (fun i : I => Finset.univ.sum (c i) - c i (x i))
    past top ≤ e →
    let E := e-past top
    let gap := fun i => c i (top i)-c i (runner i)
    let solve := fun (rounds cap : Nat) =>
      let J := Fin rounds × Fin cap
      let T := J → Option V
      ∃ (f : J → T → Option I) (decode : T → Word),
        (∀ j : J, ∀ s t : T, (∀ h : J, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
        (∀ t : T, ((Finset.univ : Finset J).filter (fun j => (f j t).isSome)).card ≤ cap) ∧
        ∀ x : Word, ∀ t : T, (∀ j, f j t = none → t j = none) →
          ((Finset.univ : Finset J).filter (fun j => (f j t).isSome ∧ (t j).isNone)).card ≤ z →
          past x + ((Finset.univ : Finset J).filter (fun j => (t j).isSome ∧
            ∃ i, f j t = some i ∧ t j ≠ some (x i))).card ≤ e →
          decode t = x
    let U := (Finset.univ : Finset I).filter (fun i => gap i ≤ E)
    let price := if U.Nonempty then U.sum (fun i => E+1-gap i) + E+z else 0
    ∀ t s : Nat, U.card = 2 →
    let D := 2*t*(s+1)
    solve (t+1) (price+s) ↔ z < D ∨ E+z ≤ D+s :=
  PEqualNP.Outside.L_lib_2139_aux.main_core
