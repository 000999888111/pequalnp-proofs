import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1846_aux

abbrev Perm (m : Nat) := Equiv.Perm (Fin m)
abbrev Probe (m : Nat) := (Fin m → Fin 4) × (Fin m → Fin 4)

private def width {m : Nat} (q : Probe m) : Nat :=
  (Finset.univ.filter (fun i => q.1 i ≠ 3)).card +
  (Finset.univ.filter (fun i => q.2 i ≠ 3)).card

private def fits (a : Fin 4) (s : Bool) : Prop :=
  a = 3 ∨ a = (if s then 1 else 2)

private instance (a : Fin 4) (s : Bool) : Decidable (fits a s) := by
  unfold fits; infer_instance

private noncomputable def ans {m : Nat} (π : Perm m) (q : Probe m) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun s : Fin m → Bool =>
    ∀ i, fits (q.1 i) (s i) ∧ fits (q.2 (π i)) (s i))).card

private def ansB {m : Nat} (π : Perm m) (q : Probe m) : Nat :=
  (Finset.univ.filter (fun s : Fin m → Bool =>
    ∀ i, fits (q.1 i) (s i) ∧ fits (q.2 (π i)) (s i))).card

private lemma ans_eq_ansB {m : Nat} (π : Perm m) (q : Probe m) : ans π q = ansB π q := by
  unfold ans ansB
  congr 1; ext s; simp

private def slotCard (a c : Fin 4) : Nat :=
  (Finset.univ.filter (fun b : Bool => fits a b ∧ fits c b)).card

private lemma slotCard_values (a c : Fin 4) :
    (a = 3 ∧ c = 3 → slotCard a c = 2) ∧
    (a = 3 ∧ (c = 1 ∨ c = 2) → slotCard a c = 1) ∧
    ((a = 1 ∨ a = 2) ∧ c = 3 → slotCard a c = 1) ∧
    (a = 1 ∧ c = 1 → slotCard a c = 1) ∧
    (a = 2 ∧ c = 2 → slotCard a c = 1) ∧
    (a = 0 ∨ c = 0 ∨ (a = 1 ∧ c = 2) ∨ (a = 2 ∧ c = 1) → slotCard a c = 0) := by
  fin_cases a <;> fin_cases c <;> decide

private lemma slotCard_ne_zero_val (a c : Fin 4) (h : slotCard a c ≠ 0) :
    slotCard a c = if a = 3 ∧ c = 3 then 2 else 1 := by
  revert h; fin_cases a <;> fin_cases c <;> decide

private lemma slotCard_zero_of_ne_zero (a c : Fin 4) (ha : a ≠ 0) (hc : c ≠ 0) :
    slotCard a c = 0 ↔ a ≠ 3 ∧ c ≠ 3 ∧ a ≠ c := by
  revert ha hc; fin_cases a <;> fin_cases c <;> decide

private lemma ansB_eq_prod {m : Nat} (π : Perm m) (q : Probe m) :
    ansB π q = ∏ i : Fin m, slotCard (q.1 i) (q.2 (π i)) := by
  unfold ansB slotCard
  have h1 : Finset.univ.filter (fun s : Fin m → Bool =>
      ∀ i, fits (q.1 i) (s i) ∧ fits (q.2 (π i)) (s i)) =
      Fintype.piFinset (fun i : Fin m =>
        Finset.univ.filter (fun b : Bool => fits (q.1 i) b ∧ fits (q.2 (π i)) b)) := by
    ext s
    simp [Fintype.mem_piFinset]
  rw [h1, Fintype.card_piFinset]

private lemma ans_eq_prod {m : Nat} (π : Perm m) (q : Probe m) :
    ans π q = ∏ i : Fin m, slotCard (q.1 i) (q.2 (π i)) :=
  (ans_eq_ansB π q).trans (ansB_eq_prod π q)

private def Uset {m : Nat} (q : Probe m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => q.1 i ≠ 3)

private def Vset {m : Nat} (q : Probe m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => q.2 j ≠ 3)

private lemma width_eq {m : Nat} (q : Probe m) :
    width q = (Uset q).card + (Vset q).card := rfl

private lemma prod_slotCard_two_or_zero {m : Nat} (π : Perm m) (q : Probe m) :
    ans π q = 0 ∨ ans π q = 2 ^ (Finset.univ.filter (fun i : Fin m => q.1 i = 3 ∧ q.2 (π i) = 3)).card := by
  rw [ans_eq_prod]
  by_cases h0 : ∃ i : Fin m, slotCard (q.1 i) (q.2 (π i)) = 0
  · left
    rcases h0 with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · right
    push Not at h0
    have hval : ∀ i : Fin m, slotCard (q.1 i) (q.2 (π i)) =
        if q.1 i = 3 ∧ q.2 (π i) = 3 then 2 else 1 := fun i =>
      slotCard_ne_zero_val (q.1 i) (q.2 (π i)) (h0 i)
    simp_rw [hval]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma free_card_bounds {m b : Nat} (π : Perm m) (q : Probe m) (hw : width q ≤ b) :
    let F := Finset.univ.filter (fun i : Fin m => q.1 i = 3 ∧ q.2 (π i) = 3)
    let lo := m - width q
    let s := min m (b / 2)
    lo ≤ F.card ∧ F.card ≤ lo + s := by
  intro F lo s
  let A := Uset q
  let B := (Vset q).map π.symm.toEmbedding
  have hBcard : B.card = (Vset q).card := Finset.card_map _
  have hF_eq : F = Finset.univ \ (A ∪ B) := by
    ext i
    simp only [F, A, B, Uset, Vset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩ (hA | ⟨j, hj, hji⟩)
      · exact hA h1
      · have hjeq : j = π i := by rw [← hji]; simp
        exact hj (hjeq ▸ h2)
    · intro h
      push Not at h
      refine ⟨h.1, ?_⟩
      by_contra hne
      exact h.2 (π i) hne (by simp)
  have hFcard : F.card = m - (A ∪ B).card := by
    rw [hF_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hunion_le : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
  have hA_le : A.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_left
  have hB_le : B.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_right
  have hw' : A.card + B.card = width q := by rw [hBcard, width_eq]
  have hAm : A.card ≤ m := by simpa using Finset.card_le_univ A
  have hBm : B.card ≤ m := by simpa using Finset.card_le_univ B
  have hmin_le : min A.card B.card ≤ s := by
    dsimp only [s]
    omega
  dsimp only [lo]
  omega

private lemma ans_range_card {m b : Nat} (q : Probe m) (hw : width q ≤ b) :
    let s := min m (b / 2)
    (Finset.univ.image (fun π : Perm m => ans π q)).card ≤ s + 2 := by
  intro s
  let lo := m - width q
  let T : Finset Nat := insert 0 ((Finset.Icc lo (lo + s)).image (fun k => 2 ^ k))
  have hsub : Finset.univ.image (fun π : Perm m => ans π q) ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨π, _, rfl⟩
    rcases prod_slotCard_two_or_zero π q with h0 | hpow
    · rw [h0]; exact Finset.mem_insert_self 0 _
    · rw [hpow]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image_of_mem
      rw [Finset.mem_Icc]
      exact free_card_bounds π q hw
  have hTcard : T.card ≤ s + 2 := by
    calc T.card ≤ ((Finset.Icc lo (lo + s)).image (fun k => 2 ^ k)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.Icc lo (lo + s)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (lo + s + 1 - lo) + 1 := by rw [Nat.card_Icc]
      _ = s + 2 := by omega
  exact le_trans (Finset.card_le_card hsub) hTcard

private noncomputable def runHist {m : Nat} (ask : List Nat → Probe m) (n : Nat) (π : Perm m) : List Nat :=
  (List.range n).foldl (fun h _ => h ++ [ans π (ask h)]) []

private lemma runHist_zero {m : Nat} (ask : List Nat → Probe m) (π : Perm m) :
    runHist ask 0 π = [] := rfl

private lemma runHist_succ {m : Nat} (ask : List Nat → Probe m) (n : Nat) (π : Perm m) :
    runHist ask (n + 1) π = runHist ask n π ++ [ans π (ask (runHist ask n π))] := by
  unfold runHist
  rw [List.range_succ, List.foldl_append]
  rfl

private lemma hist_image_card_le {m b : Nat} (ask : List Nat → Probe m)
    (hw : ∀ h, width (ask h) ≤ b) :
    ∀ n : Nat, (Finset.univ.image (fun π : Perm m => runHist ask n π)).card ≤ (min m (b / 2) + 2) ^ n := by
  intro n
  induction n with
  | zero =>
    have hsub : Finset.univ.image (fun π : Perm m => runHist ask 0 π) ⊆ {[]} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨π, _, rfl⟩
      simp [runHist_zero]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ n ih =>
    set s := min m (b / 2)
    let Prev : Finset (List Nat) := Finset.univ.image (fun π : Perm m => runHist ask n π)
    let Next : Finset (List Nat) := Finset.univ.image (fun π : Perm m => runHist ask (n + 1) π)
    have hsub : Next ⊆ Prev.biUnion (fun h =>
        (Finset.univ.image (fun π : Perm m => ans π (ask h))).image (fun y => h ++ [y])) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨π, _, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨runHist ask n π, Finset.mem_image_of_mem _ (Finset.mem_univ π), ?_⟩
      rw [runHist_succ]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))
    calc Next.card
        ≤ (Prev.biUnion (fun h =>
            (Finset.univ.image (fun π : Perm m => ans π (ask h))).image (fun y => h ++ [y]))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ h ∈ Prev, ((Finset.univ.image (fun π : Perm m => ans π (ask h))).image (fun y => h ++ [y])).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ Prev, (s + 2) := by
          apply Finset.sum_le_sum
          intro h _
          exact le_trans Finset.card_image_le (ans_range_card (ask h) (hw h))
      _ = Prev.card * (s + 2) := by simp
      _ ≤ (s + 2) ^ n * (s + 2) := Nat.mul_le_mul_right _ ih
      _ = (s + 2) ^ (n + 1) := by rw [pow_succ]

private lemma ans_eq_of_uv_equiv {m : Nat} (q : Probe m) (π₁ π₂ : Perm m)
    (huv : ∀ u ∈ Uset q, ∀ v ∈ Vset q, π₁ u = v ↔ π₂ u = v) :
    ans π₁ q = ans π₂ q := by

  by_cases h0 : (∃ i, q.1 i = 0) ∨ (∃ j, q.2 j = 0)
  · have hzero : ∀ π : Perm m, ans π q = 0 := by
      intro π
      rw [ans_eq_prod]
      rcases h0 with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Finset.prod_eq_zero (Finset.mem_univ i) ((slotCard_values _ _).2.2.2.2.2 (Or.inl hi))
      · exact Finset.prod_eq_zero (Finset.mem_univ (π.symm j))
          ((slotCard_values _ _).2.2.2.2.2 (Or.inr (Or.inl (by simp [hj]))))
    rw [hzero π₁, hzero π₂]
  · push Not at h0

    have hconf_iff : (∃ i : Fin m, slotCard (q.1 i) (q.2 (π₁ i)) = 0) ↔
        (∃ i : Fin m, slotCard (q.1 i) (q.2 (π₂ i)) = 0) := by
      have hchar : ∀ π : Perm m, (∃ i : Fin m, slotCard (q.1 i) (q.2 (π i)) = 0) ↔
          ∃ u ∈ Uset q, ∃ v ∈ Vset q, π u = v ∧ q.1 u ≠ q.2 v := by
        intro π
        constructor
        · rintro ⟨u, hu⟩
          have hne := (slotCard_zero_of_ne_zero (q.1 u) (q.2 (π u)) (h0.1 u) (h0.2 (π u))).mp hu
          exact ⟨u, by simp [Uset, hne.1], π u, by simp [Vset, hne.2.1], rfl, hne.2.2⟩
        · rintro ⟨u, hu, v, hv, hp, hneq⟩
          simp only [Uset, Vset, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          refine ⟨u, ?_⟩
          rw [hp]
          exact (slotCard_zero_of_ne_zero (q.1 u) (q.2 v) (h0.1 u) (h0.2 v)).mpr ⟨hu, hv, hneq⟩
      rw [hchar π₁, hchar π₂]
      constructor <;> rintro ⟨u, hu, v, hv, hp, hneq⟩
      · exact ⟨u, hu, v, hv, (huv u hu v hv).mp hp, hneq⟩
      · exact ⟨u, hu, v, hv, (huv u hu v hv).mpr hp, hneq⟩
    by_cases hc1 : ∃ i : Fin m, slotCard (q.1 i) (q.2 (π₁ i)) = 0
    · have hc2 := hconf_iff.mp hc1
      rcases hc1 with ⟨i1, hi1⟩; rcases hc2 with ⟨i2, hi2⟩
      rw [ans_eq_prod, ans_eq_prod, Finset.prod_eq_zero (Finset.mem_univ i1) hi1,
        Finset.prod_eq_zero (Finset.mem_univ i2) hi2]
    · have hc2 : ¬ ∃ i : Fin m, slotCard (q.1 i) (q.2 (π₂ i)) = 0 := fun h => hc1 (hconf_iff.mpr h)
      have hpow : ∀ π : Perm m, (¬ ∃ i, slotCard (q.1 i) (q.2 (π i)) = 0) →
          ans π q = 2 ^ (Finset.univ.filter (fun i : Fin m => q.1 i = 3 ∧ q.2 (π i) = 3)).card := by
        intro π hnc
        rcases prod_slotCard_two_or_zero π q with hz | hp
        · exfalso
          rw [ans_eq_prod] at hz
          rcases Finset.prod_eq_zero_iff.mp hz with ⟨i, _, hi⟩
          exact hnc ⟨i, hi⟩
        · exact hp
      rw [hpow π₁ hc1, hpow π₂ hc2]
      congr 1

      have hfree_eq : ∀ π : Perm m,
          (Finset.univ.filter (fun i : Fin m => q.1 i = 3 ∧ q.2 (π i) = 3)).card +
            ((Uset q).card + (Vset q).card) =
          m + ((Uset q).filter (fun u => π u ∈ Vset q)).card := by
        intro π
        let A := Uset q
        let B := (Vset q).map π.symm.toEmbedding
        have hBcard : B.card = (Vset q).card := Finset.card_map _
        have hF_eq : Finset.univ.filter (fun i : Fin m => q.1 i = 3 ∧ q.2 (π i) = 3) =
            Finset.univ \ (A ∪ B) := by
          ext i
          simp only [A, B, Uset, Vset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨h1, h2⟩ (hA | ⟨j, hj, hji⟩)
            · exact hA h1
            · exact hj ((by rw [← hji]; simp : j = π i) ▸ h2)
          · intro h; push Not at h
            exact ⟨h.1, by by_contra hn; exact h.2 (π i) hn (by simp)⟩
        have hI_eq : A ∩ B = (Uset q).filter (fun u => π u ∈ Vset q) := by
          ext u
          simp only [A, B, Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter]
          constructor
          · rintro ⟨hu, j, hj, hju⟩
            exact ⟨hu, (by rw [← hju]; simp : π u = j) ▸ hj⟩
          · rintro ⟨hu, hpu⟩
            exact ⟨hu, π u, hpu, by simp⟩
        have h1 : (Finset.univ \ (A ∪ B)).card + (A ∪ B).card = m := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
          have : (A ∪ B).card ≤ m := by simpa using Finset.card_le_univ (A ∪ B)
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        have h2 := Finset.card_union_add_card_inter A B
        rw [hF_eq]
        rw [hBcard, hI_eq] at h2
        change (Finset.univ \ (A ∪ B)).card + (A.card + (Vset q).card) =
          m + ((Uset q).filter (fun u => π u ∈ Vset q)).card
        omega
      have hint_eq : ((Uset q).filter (fun u => π₁ u ∈ Vset q)) =
          ((Uset q).filter (fun u => π₂ u ∈ Vset q)) := by
        ext u
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨hu, hp⟩
        · exact ⟨hu, (huv u hu (π₁ u) hp).mp rfl ▸ hp⟩
        · exact ⟨hu, (huv u hu (π₂ u) hp).mpr rfl ▸ hp⟩
      have he1 := hfree_eq π₁
      have he2 := hfree_eq π₂
      rw [hint_eq] at he1
      omega

private def hasMatch {m : Nat} (H : Finset (Fin m × Fin m)) : Prop :=
  ∃ π : Perm m, ∀ i : Fin m, (i, π i) ∈ H

private noncomputable def stepEdges {m : Nat} : List (Fin m × Fin m) → Finset (Fin m × Fin m) → Finset (Fin m × Fin m)
  | [], H => H
  | e :: es, H =>
    letI : Decidable (hasMatch (H.erase e)) := Classical.propDecidable _
    if hasMatch (H.erase e) then stepEdges es (H.erase e) else stepEdges es H

private lemma stepEdges_props {m : Nat} : ∀ (es : List (Fin m × Fin m)) (H : Finset (Fin m × Fin m)),
    hasMatch H →
    let H' := stepEdges es H
    hasMatch H' ∧ H' ⊆ H ∧ H.card ≤ H'.card + es.length ∧
    ∀ e ∈ es, (e ∉ H' ∨ ∀ π : Perm m, (∀ i, (i, π i) ∈ H') → π e.1 = e.2) := by
  intro es
  induction es with
  | nil =>
    intro H hH
    exact ⟨hH, Finset.Subset.refl _, by simp [stepEdges], by simp⟩
  | cons e es ih =>
    intro H hH
    simp only [stepEdges]
    split_ifs with hdel
    · rcases ih (H.erase e) hdel with ⟨hm', hsub', hcard', hall'⟩
      refine ⟨hm', Finset.Subset.trans hsub' (Finset.erase_subset e H), ?_, ?_⟩
      · have he_card : H.card ≤ (H.erase e).card + 1 := by
          by_cases heH : e ∈ H
          · rw [Finset.card_erase_of_mem heH]; have := Finset.card_pos.mpr ⟨e, heH⟩; omega
          · rw [Finset.erase_eq_of_notMem heH]; omega
        simp only [List.length_cons]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxes
        · left; intro hmem; exact (Finset.mem_erase.mp (hsub' hmem)).1 rfl
        · exact hall' x hxes
    · rcases ih H hH with ⟨hm', hsub', hcard', hall'⟩
      refine ⟨hm', hsub', by simp only [List.length_cons]; omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxes
      · right
        intro π hπ
        by_contra hne
        apply hdel
        refine ⟨π, fun i => ?_⟩
        rw [Finset.mem_erase]
        refine ⟨?_, hsub' (hπ i)⟩
        intro heq
        have h1 : i = x.1 := congrArg Prod.fst heq
        have h2 : π i = x.2 := congrArg Prod.snd heq
        exact hne (h1 ▸ h2)
      · exact hall' x hxes

private lemma prod_le_half_sq (a c b : Nat) (h : a + c ≤ b) :
    a * c ≤ (b / 2) * ((b + 1) / 2) := by
  have h1 : 4 * (a * c) ≤ (a + c) * (a + c) := by
    rcases le_total a c with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      have : (a + (a + d)) * (a + (a + d)) = 4 * (a * (a + d)) + d * d := by ring
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      have : ((c + d) + c) * ((c + d) + c) = 4 * ((c + d) * c) + d * d := by ring
      omega
  have h2 : (a + c) * (a + c) ≤ b * b := Nat.mul_le_mul h h
  have h3 : 4 * ((b / 2) * ((b + 1) / 2)) + (b % 2) = b * b := by
    have hdiv : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    rcases Nat.mod_two_eq_zero_or_one b with hm | hm
    · have h4 : (b + 1) / 2 = b / 2 := by omega
      rw [h4, hm]
      have : b = 2 * (b / 2) := by omega
      conv_rhs => rw [this]
      ring
    · have h4 : (b + 1) / 2 = b / 2 + 1 := by omega
      rw [h4, hm]
      have : b = 2 * (b / 2) + 1 := by omega
      conv_rhs => rw [this]
      ring
  omega

private lemma adversary_lower_bound {m b n : Nat} (ask : List Nat → Probe m)
    (decode : List Nat → Perm m)
    (hw : ∀ h, width (ask h) ≤ b)
    (hdec : ∀ π : Perm m, decode (runHist ask n π) = π) :
    m * (m - 1) ≤ 2 * n * (b / 2) * ((b + 1) / 2) := by

  have hbuild : ∀ t : Nat, ∃ (H : Finset (Fin m × Fin m)) (h : List Nat),
      hasMatch H ∧
      m * m ≤ H.card + t * ((b / 2) * ((b + 1) / 2)) ∧
      ∀ π : Perm m, (∀ i, (i, π i) ∈ H) → runHist ask t π = h := by
    intro t
    induction t with
    | zero =>
      refine ⟨Finset.univ, [], ⟨Equiv.refl _, fun i => Finset.mem_univ _⟩, ?_, fun π _ => rfl⟩
      simp
    | succ t ih =>
      rcases ih with ⟨H, h, hH, hcard, hrun⟩
      let q := ask h
      let es := (Uset q ×ˢ Vset q).toList
      let H' := stepEdges es H
      rcases stepEdges_props es H hH with ⟨hH', hsub', hstep_card, hall'⟩
      rcases hH' with ⟨π₀, hπ₀⟩
      refine ⟨H', h ++ [ans π₀ q], ⟨π₀, hπ₀⟩, ?_, ?_⟩
      · have hlen : es.length ≤ (b / 2) * ((b + 1) / 2) := by
          dsimp only [es]
          rw [Finset.length_toList, Finset.card_product]
          exact prod_le_half_sq _ _ b (by simpa [width_eq] using hw h)
        have hmul_step : (t + 1) * ((b / 2) * ((b + 1) / 2)) =
            t * ((b / 2) * ((b + 1) / 2)) + (b / 2) * ((b + 1) / 2) := by ring
        have hsc : H.card ≤ H'.card + es.length := hstep_card
        omega
      · intro π hπ
        rw [runHist_succ, hrun π (fun i => hsub' (hπ i))]
        congr 2
        apply ans_eq_of_uv_equiv q π π₀
        intro u hu v hv
        have hmem : (u, v) ∈ es := Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨hu, hv⟩)
        rcases hall' (u, v) hmem with hnot | hforce
        · constructor <;> intro heq
          · exfalso; exact hnot (heq ▸ hπ u)
          · exfalso; exact hnot (heq ▸ hπ₀ u)
        · have hp1 := hforce π hπ
          have hp0 := hforce π₀ hπ₀
          exact ⟨fun _ => hp0, fun _ => hp1⟩
  rcases hbuild n with ⟨H, h, ⟨π₀, hπ₀⟩, hcard, hrun⟩

  have huniq : ∀ π : Perm m, (∀ i, (i, π i) ∈ H) → π = π₀ := by
    intro π hπ
    have e1 := hdec π
    have e2 := hdec π₀
    rw [hrun π hπ] at e1
    rw [hrun π₀ hπ₀] at e2
    exact e1.symm.trans e2

  let M : Finset (Fin m × Fin m) := Finset.univ \ H
  have hMcard : M.card = m * m - H.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp

  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
  have hpairs_card : 2 * pairs.card = m * (m - 1) := by
    let pairs2 : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.2 < p.1)
    let off : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hunion : off = pairs ∪ pairs2 := by
      ext ⟨i, j⟩
      simp only [off, pairs, pairs2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint pairs pairs2 := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [pairs, pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    have hsym : pairs2.card = pairs.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨i, j⟩ h; simp only [pairs, pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h
      · intro ⟨a, b⟩ _ ⟨c, d⟩ _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
      · intro ⟨i, j⟩ h; exact ⟨(j, i), by simpa [pairs, pairs2] using h, rfl⟩
    have hoff_card : off.card + m = m * m := by
      let diag : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 = p.2)
      have hdcard : diag.card = m := by
        have : diag = Finset.univ.image (fun i : Fin m => (i, i)) := by
          ext ⟨i, j⟩; simp [diag, eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
        simp
      have htot : diag.card + off.card = m * m := by
        have hu : diag ∪ off = Finset.univ := by
          ext ⟨i, j⟩; simp only [diag, off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact em _
        have hd : Disjoint diag off := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [← Finset.card_union_of_disjoint hd, hu]; simp
      omega
    have h2 : off.card = 2 * pairs.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, hsym]; omega
    have hmul : m * (m - 1) + m = m * m := by
      cases m with
      | zero => rfl
      | succ k => simp [Nat.mul_succ]
    omega

  let pick : Fin m × Fin m → Fin m × Fin m := fun p =>
    if (p.1, π₀ p.2) ∉ H then (p.1, π₀ p.2) else (p.2, π₀ p.1)
  have hpick_mem : ∀ p ∈ pairs, pick p ∈ M := by
    intro ⟨i, j⟩ hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [pick, M]
    rw [Finset.mem_sdiff]
    by_cases h1 : (i, π₀ j) ∈ H
    · rw [if_neg (not_not.mpr h1)]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h2
      let π₁ : Perm m := (Equiv.swap i j).trans π₀
      have hπ₁_H : ∀ x : Fin m, (x, π₁ x) ∈ H := by
        intro x
        by_cases hxi : x = i
        · subst hxi; simpa [π₁] using h1
        · by_cases hxj : x = j
          · subst hxj; simpa [π₁] using h2
          · simp only [π₁, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hxi hxj]
            exact hπ₀ x
      have heq := huniq π₁ hπ₁_H
      have hi_eq : π₁ i = π₀ i := congrArg (fun f => f i) heq
      simp only [π₁, Equiv.trans_apply, Equiv.swap_apply_left] at hi_eq
      exact (ne_of_lt hp) (π₀.injective hi_eq).symm
    · rw [if_pos h1]
      exact ⟨Finset.mem_univ _, h1⟩
  have hpick_inj : Set.InjOn pick ↑pairs := by
    intro ⟨i₁, j₁⟩ hp1 ⟨i₂, j₂⟩ hp2 heq
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    dsimp only [pick] at heq
    by_cases h1 : (i₁, π₀ j₁) ∈ H <;> by_cases h2 : (i₂, π₀ j₂) ∈ H
    · rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)] at heq
      rcases Prod.mk.inj heq with ⟨ha, hb⟩
      exact Prod.ext (π₀.injective hb) ha
    · rw [if_neg (not_not.mpr h1), if_pos h2] at heq
      rcases Prod.mk.inj heq with ⟨ha, hb⟩
      have hb' := π₀.injective hb
      exfalso; exact lt_asymm hp1 (ha ▸ hb' ▸ hp2)
    · rw [if_pos h1, if_neg (not_not.mpr h2)] at heq
      rcases Prod.mk.inj heq with ⟨ha, hb⟩
      have hb' := π₀.injective hb
      exfalso; exact lt_asymm hp1 (ha ▸ hb' ▸ hp2)
    · rw [if_pos h1, if_pos h2] at heq
      rcases Prod.mk.inj heq with ⟨ha, hb⟩
      exact Prod.ext ha (π₀.injective hb)
  have hpairs_le : pairs.card ≤ M.card :=
    Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
  have : m * m - H.card ≤ n * ((b / 2) * ((b + 1) / 2)) := by omega
  have : 2 * (n * ((b / 2) * ((b + 1) / 2))) = 2 * n * (b / 2) * ((b + 1) / 2) := by ring
  omega

private def posProbe {m : Nat} (U V : Finset (Fin m)) : Probe m :=
  (fun i => if i ∈ U then 1 else 3, fun j => if j ∈ V then 1 else 3)

private lemma posProbe_width {m : Nat} (U V : Finset (Fin m)) :
    width (posProbe U V) = U.card + V.card := by
  unfold width posProbe
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext j; simp

private lemma posProbe_plus {m : Nat} (U V : Finset (Fin m)) (i : Fin m) :
    ((posProbe U V).1 i = 3 ∨ (posProbe U V).1 i = 1) ∧
    ((posProbe U V).2 i = 3 ∨ (posProbe U V).2 i = 1) := by
  unfold posProbe
  constructor <;> (dsimp only; split_ifs <;> simp)

private def rectCount {m : Nat} (π : Perm m) (U V : Finset (Fin m)) : Nat :=
  (U.filter (fun i => π i ∈ V)).card

private lemma ans_posProbe {m : Nat} (π : Perm m) (U V : Finset (Fin m)) :
    ans π (posProbe U V) = 2 ^ (m + rectCount π U V - (U.card + V.card)) := by
  rw [ans_eq_prod]
  have hslot : ∀ i : Fin m, slotCard ((posProbe U V).1 i) ((posProbe U V).2 (π i)) =
      if i ∉ U ∧ π i ∉ V then 2 else 1 := by
    intro i
    unfold posProbe
    by_cases h1 : i ∈ U <;> by_cases h2 : π i ∈ V <;> simp [h1, h2] <;> decide
  simp_rw [hslot]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  let B := V.map π.symm.toEmbedding
  have hBcard : B.card = V.card := Finset.card_map _
  have hF : Finset.univ.filter (fun i : Fin m => i ∉ U ∧ π i ∉ V) = Finset.univ \ (U ∪ B) := by
    ext i
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩ (hU | ⟨j, hj, hji⟩)
      · exact h1 hU
      · exact h2 ((by rw [← hji]; simp : j = π i) ▸ hj)
    · intro h; push Not at h
      exact ⟨h.1, fun hp => h.2 (π i) hp (by simp)⟩
  have hI : U ∩ B = U.filter (fun i => π i ∈ V) := by
    ext i
    simp only [B, Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter]
    constructor
    · rintro ⟨hu, j, hj, hji⟩; exact ⟨hu, (by rw [← hji]; simp : π i = j) ▸ hj⟩
    · rintro ⟨hu, hp⟩; exact ⟨hu, π i, hp, by simp⟩
  have h1 : (Finset.univ \ (U ∪ B)).card = m - (U ∪ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  have h2 := Finset.card_union_add_card_inter U B
  have h3 : (U ∪ B).card ≤ m := by simpa using Finset.card_le_univ (U ∪ B)
  rw [hF, h1]
  unfold rectCount
  rw [← hI, ← hBcard]
  omega

private lemma decode_rectCount {m : Nat} (π : Perm m) (U V : Finset (Fin m)) :
    Nat.log 2 (ans π (posProbe U V)) + (U.card + V.card) - m = rectCount π U V := by
  rw [ans_posProbe, Nat.log_pow (by omega : 1 < 2)]

  let B := V.map π.symm.toEmbedding
  have hBcard : B.card = V.card := Finset.card_map _
  have hI : (U ∩ B).card = rectCount π U V := by
    congr 1; ext i
    simp only [B, Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter]
    constructor
    · rintro ⟨hu, j, hj, hji⟩; exact ⟨hu, (by rw [← hji]; simp : π i = j) ▸ hj⟩
    · rintro ⟨hu, hp⟩; exact ⟨hu, π i, hp, by simp⟩
  have h2 := Finset.card_union_add_card_inter U B
  have h3 : (U ∪ B).card ≤ m := by simpa using Finset.card_le_univ (U ∪ B)
  omega

private noncomputable def splitHalf {m : Nat} (U : Finset (Fin m)) : Finset (Fin m) × Finset (Fin m) :=
  let L := U.toList
  let k := L.length / 2
  ((L.take k).toFinset, (L.drop k).toFinset)

private lemma splitHalf_props {m : Nat} (U : Finset (Fin m)) :
    let p := splitHalf U
    Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = U ∧
    p.1.card = U.card / 2 ∧ p.2.card = (U.card + 1) / 2 := by
  dsimp only [splitHalf]
  set L := U.toList
  set k := L.length / 2
  have hnd : L.Nodup := Finset.nodup_toList U
  have hlen : L.length = U.card := Finset.length_toList U
  have hcat : L.take k ++ L.drop k = L := List.take_append_drop k L
  have hnd_cat : (L.take k ++ L.drop k).Nodup := by rw [hcat]; exact hnd
  have hnd1 : (L.take k).Nodup := (List.nodup_append.mp hnd_cat).1
  have hnd2 : (L.drop k).Nodup := (List.nodup_append.mp hnd_cat).2.1
  have hdisj_l : ∀ a ∈ L.take k, ∀ b ∈ L.drop k, a ≠ b := (List.nodup_append.mp hnd_cat).2.2
  have hdisj : Disjoint (L.take k).toFinset (L.drop k).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hdisj_l x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
  have hunion : (L.take k).toFinset ∪ (L.drop k).toFinset = U := by
    ext x
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append, hcat, Finset.mem_toList]
  have hc1 : (L.take k).toFinset.card = U.card / 2 := by
    rw [List.toFinset_card_of_nodup hnd1, List.length_take]
    omega
  have hc2 : (L.drop k).toFinset.card = (U.card + 1) / 2 := by
    rw [List.toFinset_card_of_nodup hnd2, List.length_drop]
    omega
  exact ⟨hdisj, hunion, hc1, hc2⟩

private lemma half_le_pow {a t : Nat} (h : a ≤ 2 ^ (t + 1)) :
    a / 2 ≤ 2 ^ t ∧ (a + 1) / 2 ≤ 2 ^ t := by
  rw [pow_succ] at h
  omega

private abbrev Rect (m : Nat) := Finset (Fin m) × Finset (Fin m) × Nat

private def blockOf (m s r : Nat) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => r * s ≤ i.val ∧ i.val < (r + 1) * s)

private lemma blockOf_card_le (m s r : Nat) : (blockOf m s r).card ≤ s := by
  have hsub : (blockOf m s r).image Fin.val ⊆ Finset.Ico (r * s) ((r + 1) * s) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_Ico]; exact hi
  calc (blockOf m s r).card
      = ((blockOf m s r).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Ico (r * s) ((r + 1) * s)).card := Finset.card_le_card hsub
    _ = (r + 1) * s - r * s := Nat.card_Ico _ _
    _ = s := by rw [Nat.add_mul, Nat.one_mul]; omega

private lemma mem_blockOf_unique {m s : Nat} (hs : 0 < s) (i : Fin m) :
    let k := (m + s - 1) / s
    i.val / s < k ∧ ∀ r < k, i ∈ blockOf m s r ↔ r = i.val / s := by
  intro k
  have hlt : i.val / s < k := by
    dsimp only [k]
    have h1 : i.val + 1 ≤ m := i.isLt
    have h2 : (i.val / s + 1) * s ≤ m + s - 1 := by
      have := Nat.div_mul_le_self i.val s
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hs).mpr h2)
  refine ⟨hlt, fun r _ => ?_⟩
  simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨h1, h2⟩
    have ha : r ≤ i.val / s := (Nat.le_div_iff_mul_le hs).mpr h1
    have hb : i.val / s < r + 1 := (Nat.div_lt_iff_lt_mul hs).mpr h2
    omega
  · intro hr; subst hr
    exact ⟨Nat.div_mul_le_self i.val s, by
      have h1 : s * (i.val / s) + i.val % s = i.val := Nat.div_add_mod i.val s
      have h2 := Nat.mod_lt i.val hs
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (i.val / s) s]; omega⟩

private def parsePhase0 (m s : Nat) (h : List Nat) : List (Rect m) :=
  let k := (m + s - 1) / s
  (List.range (k * k)).filterMap fun idx =>
    let r := idx / k
    let c := idx % k
    let U := blockOf m s r
    let V := blockOf m s c
    let y := h.getD idx 0
    let cnt := Nat.log 2 y + (U.card + V.card) - m
    if 0 < cnt then some (U, V, cnt) else none

private noncomputable def applyHalfStep {m : Nat} (left : Bool) (R : List (Rect m)) (h : List Nat) (off : Nat) : List (Rect m) :=
  (List.range R.length).flatMap fun idx =>
    match R[idx]? with
    | none => []
    | some (U, V, cnt) =>
      let y := h.getD (off + idx) 0
      if left then
        let (U0, U1) := splitHalf U
        let c0 := Nat.log 2 y + (U0.card + V.card) - m
        let c1 := cnt - c0
        (if 0 < c0 then [(U0, V, c0)] else []) ++ (if 0 < c1 then [(U1, V, c1)] else [])
      else
        let (V0, V1) := splitHalf V
        let c0 := Nat.log 2 y + (U.card + V0.card) - m
        let c1 := cnt - c0
        (if 0 < c0 then [(U, V0, c0)] else []) ++ (if 0 < c1 then [(U, V1, c1)] else [])

private noncomputable def parseHalfSteps (m s : Nat) (h : List Nat) : Nat → List (Rect m)
  | 0 => parsePhase0 m s h
  | t + 1 =>
    let k := (m + s - 1) / s
    let R := parseHalfSteps m s h t
    applyHalfStep (t % 2 == 0) R h (k * k + t * m)

private noncomputable def askAlgo (m s : Nat) (h : List Nat) : Probe m :=
  let k := (m + s - 1) / s
  let len := h.length
  if len < k * k then
    posProbe (blockOf m s (len / k)) (blockOf m s (len % k))
  else
    let rem := len - k * k
    let step := rem / m
    let idx := rem % m
    let R := parseHalfSteps m s h step
    match R[idx]? with
    | none => posProbe ∅ ∅
    | some (U, V, _) =>
      if step % 2 == 0 then
        posProbe (splitHalf U).1 V
      else
        posProbe U (splitHalf V).1

private def GoodRects {m : Nat} (π : Perm m) (bu bv : Nat) (R : List (Rect m)) : Prop :=
  (∀ x ∈ R, 0 < x.2.2 ∧ x.1.card ≤ bu ∧ x.2.1.card ≤ bv ∧ x.2.2 = rectCount π x.1 x.2.1) ∧
  (∀ i : Fin m, ∃ x ∈ R, i ∈ x.1 ∧ π i ∈ x.2.1) ∧
  (R.map (fun x => x.2.2)).sum = m

private lemma goodRects_length_le {m : Nat} {π : Perm m} {bu bv : Nat} {R : List (Rect m)}
    (hG : GoodRects π bu bv R) : R.length ≤ m := by
  have h1 : R.length ≤ (R.map (fun x => x.2.2)).sum := by
    have hpos := hG.1
    clear hG
    induction R with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hx : 0 < x.2.2 := (hpos x List.mem_cons_self).1
      have hxs := ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
      omega
  have hsum := hG.2.2
  omega

private lemma askAlgo_valid {m b : Nat} (hm : 0 < m) (hb : 2 ≤ b) (h : List Nat) :
    let s := min m (b / 2)
    width (askAlgo m s h) ≤ b ∧
    ∀ i, ((askAlgo m s h).1 i = 3 ∨ (askAlgo m s h).1 i = 1) ∧
         ((askAlgo m s h).2 i = 3 ∨ (askAlgo m s h).2 i = 1) := by
  intro s
  have hs2 : 2 * s ≤ b := by dsimp only [s]; omega

  have hparse_sz : ∀ step x, x ∈ parseHalfSteps m s h step → x.1.card ≤ s ∧ x.2.1.card ≤ s := by
    intro step
    induction step with
    | zero =>
      intro x hx
      simp only [parseHalfSteps, parsePhase0, List.mem_filterMap, List.mem_range] at hx
      rcases hx with ⟨idx, _, hsome⟩
      split_ifs at hsome with hpos
      · injection hsome with hxeq
        rw [← hxeq]
        exact ⟨blockOf_card_le m s _, blockOf_card_le m s _⟩
    | succ t ih =>
      intro x hx
      simp only [parseHalfSteps, applyHalfStep, List.mem_flatMap, List.mem_range] at hx
      rcases hx with ⟨idx, _, hx'⟩
      cases hget : (parseHalfSteps m s h t)[idx]? with
      | none => rw [hget] at hx'; simp at hx'
      | some r =>
        rcases r with ⟨U, V, cnt⟩
        rw [hget] at hx'
        have hr := ih (U, V, cnt) (List.mem_of_getElem? hget)
        dsimp only at hr
        split_ifs at hx' with hleft
        · have hsp := splitHalf_props U
          have hs1 := hsp.2.2.1; have hs2' := hsp.2.2.2
          rcases List.mem_append.mp hx' with h0 | h1
          · split_ifs at h0 <;> simp at h0
            subst h0; dsimp only; exact ⟨by omega, hr.2⟩
          · split_ifs at h1 <;> simp at h1
            subst h1; dsimp only; exact ⟨by omega, hr.2⟩
        · have hsp := splitHalf_props V
          have hs1 := hsp.2.2.1; have hs2' := hsp.2.2.2
          rcases List.mem_append.mp hx' with h0 | h1
          · split_ifs at h0 <;> simp at h0
            subst h0; dsimp only; exact ⟨hr.1, by omega⟩
          · split_ifs at h1 <;> simp at h1
            subst h1; dsimp only; exact ⟨hr.1, by omega⟩
  unfold askAlgo
  dsimp only
  by_cases hlt : h.length < ((m + s - 1) / s) * ((m + s - 1) / s)
  · rw [if_pos hlt]
    refine ⟨?_, posProbe_plus _ _⟩
    rw [posProbe_width]
    have h1 := blockOf_card_le m s (h.length / ((m + s - 1) / s))
    have h2 := blockOf_card_le m s (h.length % ((m + s - 1) / s))
    omega
  · rw [if_neg hlt]
    cases hget : (parseHalfSteps m s h ((h.length - ((m + s - 1) / s) * ((m + s - 1) / s)) / m))[(h.length - ((m + s - 1) / s) * ((m + s - 1) / s)) % m]? with
    | none =>
      refine ⟨?_, posProbe_plus _ _⟩
      rw [posProbe_width]; simp
    | some r =>
      rcases r with ⟨U, V, cnt⟩
      have hr := hparse_sz _ (U, V, cnt) (List.mem_of_getElem? hget)
      dsimp only at hr ⊢
      by_cases hev : (((h.length - ((m + s - 1) / s) * ((m + s - 1) / s)) / m) % 2 == 0) = true
      · rw [if_pos hev]
        refine ⟨?_, posProbe_plus _ _⟩
        rw [posProbe_width]
        have hsp := splitHalf_props U
        have hs1 := hsp.2.2.1
        omega
      · rw [if_neg hev]
        refine ⟨?_, posProbe_plus _ _⟩
        rw [posProbe_width]
        have hsp := splitHalf_props V
        have hs1 := hsp.2.2.1
        omega

private lemma list_getD_prefix {α : Type*} (h₁ h₂ : List α) (i : Nat) (d : α) (hi : i < h₁.length) :
    (h₁ ++ h₂).getD i d = h₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma parsePhase0_prefix (m s : Nat) (h₁ h₂ : List Nat)
    (hlen : ((m + s - 1) / s) * ((m + s - 1) / s) ≤ h₁.length) :
    parsePhase0 m s (h₁ ++ h₂) = parsePhase0 m s h₁ := by
  unfold parsePhase0
  apply List.filterMap_congr
  intro idx hidx
  rw [List.mem_range] at hidx
  rw [list_getD_prefix h₁ h₂ idx 0 (by omega)]

private lemma runHist_length {m : Nat} (ask : List Nat → Probe m) (n : Nat) (π : Perm m) :
    (runHist ask n π).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runHist_succ, List.length_append, ih]; simp

private lemma runHist_take {m : Nat} (ask : List Nat → Probe m) (π : Perm m) :
    ∀ {a n : Nat}, a ≤ n → (runHist ask n π).take a = runHist ask a π := by
  intro a n
  induction n with
  | zero =>
    intro h; have : a = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro h
    by_cases heq : a = n + 1
    · subst heq; rw [List.take_of_length_le (by rw [runHist_length])]
    · have hle : a ≤ n := by omega
      rw [runHist_succ, List.take_append_of_le_length (by rw [runHist_length]; exact hle)]
      exact ih hle

private lemma runHist_getD {m : Nat} (ask : List Nat → Probe m) (π : Perm m) {i n : Nat} (hi : i < n) :
    (runHist ask n π).getD i 0 = ans π (ask (runHist ask i π)) := by
  have htake := runHist_take ask π (Nat.succ_le_of_lt hi)
  have hlen : i < (runHist ask (i + 1) π).length := by rw [runHist_length]; omega
  have h1 : (runHist ask n π).getD i 0 = (runHist ask (i + 1) π).getD i 0 := by
    rw [← htake]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : i < i + 1)]
  rw [h1, runHist_succ]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [runHist_length])]
  simp [runHist_length]

private lemma phase0_good {m s n : Nat} (hm : 0 < m) (hs : 0 < s) (π : Perm m)
    (hn : ((m + s - 1) / s) * ((m + s - 1) / s) ≤ n) :
    GoodRects π s s (parsePhase0 m s (runHist (askAlgo m s) n π)) := by
  set k := (m + s - 1) / s
  set h := runHist (askAlgo m s) n π

  have hentry : ∀ idx < k * k,
      h.getD idx 0 = ans π (posProbe (blockOf m s (idx / k)) (blockOf m s (idx % k))) := by
    intro idx hidx
    rw [runHist_getD _ _ (lt_of_lt_of_le hidx hn)]
    unfold askAlgo
    rw [runHist_length, if_pos hidx]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [parsePhase0, List.mem_filterMap, List.mem_range] at hx
    rcases hx with ⟨idx, hidx, hsome⟩
    have hy := hentry idx hidx
    rw [hy, decode_rectCount] at hsome
    split_ifs at hsome with hpos
    · injection hsome with hxeq
      rw [← hxeq]
      exact ⟨hpos, blockOf_card_le m s _, blockOf_card_le m s _, rfl⟩
  · intro i
    have hi := mem_blockOf_unique (m := m) hs i
    have hpi := mem_blockOf_unique (m := m) hs (π i)
    set r := i.val / s
    set c := (π i).val / s
    have hr : r < k := hi.1
    have hc : c < k := hpi.1
    set idx := r * k + c
    have hidx : idx < k * k := by
      have h1 : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k hr
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hdiv : idx / k = r := by
      have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hc
      dsimp only [idx]
      rw [Nat.mul_comm r k, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hc, Nat.add_zero]
    have hmod : idx % k = c := by
      dsimp only [idx]
      rw [Nat.mul_comm r k, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have hiU : i ∈ blockOf m s r := (hi.2 r hr).mpr rfl
    have hpiV : π i ∈ blockOf m s c := (hpi.2 c hc).mpr rfl
    have hcnt_pos : 0 < rectCount π (blockOf m s r) (blockOf m s c) := by
      unfold rectCount
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiU, hpiV⟩⟩
    refine ⟨(blockOf m s r, blockOf m s c, rectCount π (blockOf m s r) (blockOf m s c)), ?_, hiU, hpiV⟩
    simp only [parsePhase0, List.mem_filterMap, List.mem_range]
    refine ⟨idx, hidx, ?_⟩
    rw [hdiv, hmod, hentry idx hidx, hdiv, hmod, decode_rectCount, if_pos hcnt_pos]
  ·
    have hmap : ((parsePhase0 m s h).map (fun x => x.2.2)).sum =
        ((List.range (k * k)).map (fun idx => rectCount π (blockOf m s (idx / k)) (blockOf m s (idx % k)))).sum := by
      unfold parsePhase0
      have hsub : ∀ L : List Nat, (∀ idx ∈ L, idx < k * k) →
          ((L.filterMap (fun idx =>
            let r := idx / k; let c := idx % k
            let U := blockOf m s r; let V := blockOf m s c
            let cnt := Nat.log 2 (h.getD idx 0) + (U.card + V.card) - m
            if 0 < cnt then some (U, V, cnt) else none)).map (fun x => x.2.2)).sum =
          (L.map (fun idx => rectCount π (blockOf m s (idx / k)) (blockOf m s (idx % k)))).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons idx rest ih =>
          intro hL
          have hidx := hL idx List.mem_cons_self
          have hrest := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          have hcnt : Nat.log 2 (h.getD idx 0) + ((blockOf m s (idx / k)).card + (blockOf m s (idx % k)).card) - m =
              rectCount π (blockOf m s (idx / k)) (blockOf m s (idx % k)) := by
            rw [hentry idx hidx, decode_rectCount]
          rw [hcnt]
          split_ifs with hpos
          · simp only [List.map_cons, List.sum_cons, hrest]
          · have hz : rectCount π (blockOf m s (idx / k)) (blockOf m s (idx % k)) = 0 := by omega
            rw [hz, Nat.zero_add, hrest]
      exact hsub (List.range (k * k)) (fun idx hidx => List.mem_range.mp hidx)
    rw [hmap]

    have hlist_sum : ∀ (N : Nat) (f : Nat → Nat),
        ((List.range N).map f).sum = ∑ idx ∈ Finset.range N, f idx := by
      intro N f
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ihN]
        simp
    rw [hlist_sum]
    have hsum_eq : ∑ idx ∈ Finset.range (k * k), rectCount π (blockOf m s (idx / k)) (blockOf m s (idx % k)) =
        ∑ i : Fin m, ((Finset.range (k * k)).filter (fun idx => i ∈ blockOf m s (idx / k) ∧ π i ∈ blockOf m s (idx % k))).card := by
      simp only [rectCount]
      have h1 : ∀ idx, ((blockOf m s (idx / k)).filter (fun i => π i ∈ blockOf m s (idx % k))).card =
          ∑ i : Fin m, if i ∈ blockOf m s (idx / k) ∧ π i ∈ blockOf m s (idx % k) then 1 else 0 := by
        intro idx
        rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
        congr 1; ext i; simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_filter]
    rw [hsum_eq]
    have hone : ∀ i : Fin m, ((Finset.range (k * k)).filter (fun idx =>
        i ∈ blockOf m s (idx / k) ∧ π i ∈ blockOf m s (idx % k))).card = 1 := by
      intro i
      have hi := mem_blockOf_unique (m := m) hs i
      have hpi := mem_blockOf_unique (m := m) hs (π i)
      set r := i.val / s; set c := (π i).val / s
      have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hpi.1
      have hset : (Finset.range (k * k)).filter (fun idx =>
          i ∈ blockOf m s (idx / k) ∧ π i ∈ blockOf m s (idx % k)) = {r * k + c} := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hidx, h1, h2⟩
          have hd : idx / k < k := (Nat.div_lt_iff_lt_mul hkpos).mpr (by rw [Nat.mul_comm]; exact hidx)
          have hm' : idx % k < k := Nat.mod_lt idx hkpos
          have er := (hi.2 (idx / k) hd).mp h1
          have ec := (hpi.2 (idx % k) hm').mp h2
          have hdm := Nat.div_add_mod idx k
          rw [er, ec] at hdm; rw [Nat.mul_comm] at hdm; omega
        · rintro rfl
          have hidx : r * k + c < k * k := by
            have h1 : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi.1
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hdiv : (r * k + c) / k = r := by
            rw [Nat.mul_comm r k, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hpi.1, Nat.add_zero]
          have hmod : (r * k + c) % k = c := by
            rw [Nat.mul_comm r k, Nat.mul_add_mod, Nat.mod_eq_of_lt hpi.1]
          exact ⟨hidx, by rw [hdiv]; exact (hi.2 r hi.1).mpr rfl, by rw [hmod]; exact (hpi.2 c hpi.1).mpr rfl⟩
      rw [hset]; simp
    simp_rw [hone]; simp

private lemma halfSteps_good {m s : Nat} (hm : 0 < m) (hs : 0 < s) (π : Perm m) :
    let k := (m + s - 1) / s
    let d := Nat.clog 2 s
    ∀ t ≤ 2 * d, ∀ n, k * k + t * m ≤ n →
      let R := parseHalfSteps m s (runHist (askAlgo m s) n π) t
      (∀ n', k * k + t * m ≤ n' → parseHalfSteps m s (runHist (askAlgo m s) n' π) t = R) ∧
      GoodRects π (2 ^ (d - (t + 1) / 2)) (2 ^ (d - t / 2)) R := by
  intro k d t
  induction t with
  | zero =>
    intro _ n hn
    have hsd : s ≤ 2 ^ d := Nat.le_pow_clog (by omega : 1 < 2) s
    refine ⟨?_, ?_⟩
    · intro n' hn'
      simp only [parseHalfSteps]
      have h1 : runHist (askAlgo m s) n π =
          runHist (askAlgo m s) (k * k) π ++ (runHist (askAlgo m s) n π).drop (k * k) := by
        rw [← runHist_take (askAlgo m s) π (by omega : k * k ≤ n), List.take_append_drop]
      have h2 : runHist (askAlgo m s) n' π =
          runHist (askAlgo m s) (k * k) π ++ (runHist (askAlgo m s) n' π).drop (k * k) := by
        rw [← runHist_take (askAlgo m s) π (by omega : k * k ≤ n'), List.take_append_drop]
      rw [h1, h2, parsePhase0_prefix _ _ _ _ (by rw [runHist_length]),
        parsePhase0_prefix _ _ _ _ (by rw [runHist_length])]
    · have h0 := phase0_good hm hs π (by omega : k * k ≤ n)
      refine ⟨fun x hx => ?_, h0.2.1, h0.2.2⟩
      rcases h0.1 x hx with ⟨hp, hu, hv, hc⟩
      exact ⟨hp, le_trans hu hsd, le_trans hv hsd, hc⟩
  | succ t ih =>
    intro htle n hn
    have hprev_n : k * k + t * m ≤ n := by rw [Nat.add_mul, Nat.one_mul] at hn; omega
    rcases ih (by omega) n hprev_n with ⟨hstable, hgood⟩
    set R := parseHalfSteps m s (runHist (askAlgo m s) n π) t
    have hRlen : R.length ≤ m := goodRects_length_le hgood

    have hq_at : ∀ n', k * k + (t + 1) * m ≤ n' →
        ∀ idx (hidx : idx < R.length),
          let r := R[idx]
          (runHist (askAlgo m s) n' π).getD (k * k + t * m + idx) 0 =
          ans π (if t % 2 == 0 then posProbe (splitHalf r.1).1 r.2.1 else posProbe r.1 (splitHalf r.2.1).1) := by
      intro n' hn' idx hidx
      have hpos : k * k + t * m + idx < n' := by
        rw [Nat.add_mul, Nat.one_mul] at hn'; omega
      rw [runHist_getD _ _ hpos]
      dsimp only
      conv_lhs => arg 2; rw [askAlgo]
      dsimp only
      rw [runHist_length]
      have hnotlt : ¬ (k * k + t * m + idx < k * k) := by omega
      rw [if_neg hnotlt]
      have hrem : k * k + t * m + idx - k * k = t * m + idx := by omega
      have hdiv : (t * m + idx) / m = t := by
        rw [Nat.mul_comm t m, Nat.mul_add_div hm, Nat.div_eq_of_lt (lt_of_lt_of_le hidx hRlen), Nat.add_zero]
      have hmod : (t * m + idx) % m = idx := by
        rw [Nat.mul_comm t m, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hidx hRlen)]
      rw [hrem, hdiv, hmod]
      have hR_eq : parseHalfSteps m s (runHist (askAlgo m s) (k * k + t * m + idx) π) t = R :=
        hstable (k * k + t * m + idx) (by omega)
      rw [hR_eq]
      have hget : R[idx]? = some R[idx] := List.getElem?_eq_getElem hidx
      rw [hget]

    have hstep_eq : ∀ n', k * k + (t + 1) * m ≤ n' →
        parseHalfSteps m s (runHist (askAlgo m s) n' π) (t + 1) =
        R.flatMap (fun r =>
          if t % 2 == 0 then
            let p := splitHalf r.1
            let c0 := rectCount π p.1 r.2.1
            let c1 := rectCount π p.2 r.2.1
            (if 0 < c0 then [(p.1, r.2.1, c0)] else []) ++ (if 0 < c1 then [(p.2, r.2.1, c1)] else [])
          else
            let p := splitHalf r.2.1
            let c0 := rectCount π r.1 p.1
            let c1 := rectCount π r.1 p.2
            (if 0 < c0 then [(r.1, p.1, c0)] else []) ++ (if 0 < c1 then [(r.1, p.2, c1)] else [])) := by
      intro n' hn'
      simp only [parseHalfSteps]
      have hR_eq : parseHalfSteps m s (runHist (askAlgo m s) n' π) t = R :=
        hstable n' (by rw [Nat.add_mul, Nat.one_mul] at hn'; omega)
      rw [hR_eq]
      unfold applyHalfStep

      have hgen : ∀ (L : List Nat), (∀ idx ∈ L, idx < R.length) →
          L.flatMap (fun idx =>
            match R[idx]? with
            | none => []
            | some (U, V, cnt) =>
              let y := (runHist (askAlgo m s) n' π).getD (k * k + t * m + idx) 0
              if t % 2 == 0 then
                let p := splitHalf U
                let c0 := Nat.log 2 y + (p.1.card + V.card) - m
                let c1 := cnt - c0
                (if 0 < c0 then [(p.1, V, c0)] else []) ++ (if 0 < c1 then [(p.2, V, c1)] else [])
              else
                let p := splitHalf V
                let c0 := Nat.log 2 y + (U.card + p.1.card) - m
                let c1 := cnt - c0
                (if 0 < c0 then [(U, p.1, c0)] else []) ++ (if 0 < c1 then [(U, p.2, c1)] else [])) =
          L.flatMap (fun idx =>
            match R[idx]? with
            | none => []
            | some r =>
              if t % 2 == 0 then
                let p := splitHalf r.1
                let c0 := rectCount π p.1 r.2.1
                let c1 := rectCount π p.2 r.2.1
                (if 0 < c0 then [(p.1, r.2.1, c0)] else []) ++ (if 0 < c1 then [(p.2, r.2.1, c1)] else [])
              else
                let p := splitHalf r.2.1
                let c0 := rectCount π r.1 p.1
                let c1 := rectCount π r.1 p.2
                (if 0 < c0 then [(r.1, p.1, c0)] else []) ++ (if 0 < c1 then [(r.1, p.2, c1)] else [])) := by
        intro L hL
        apply List.flatMap_congr
        intro idx hidx
        have hlt := hL idx hidx
        have hget : R[idx]? = some R[idx] := List.getElem?_eq_getElem hlt
        rw [hget]
        have hr_mem : R[idx] ∈ R := List.getElem_mem hlt
        have hr_cnt : R[idx].2.2 = rectCount π R[idx].1 R[idx].2.1 := (hgood.1 _ hr_mem).2.2.2
        have hy := hq_at n' hn' idx hlt
        dsimp only at hy ⊢
        rw [hy]
        by_cases hev : (t % 2 == 0) = true
        · rw [if_pos hev, if_pos hev, if_pos hev, decode_rectCount]
          have hsp := splitHalf_props R[idx].1
          have hsum_rc : rectCount π (splitHalf R[idx].1).1 R[idx].2.1 +
              rectCount π (splitHalf R[idx].1).2 R[idx].2.1 = rectCount π R[idx].1 R[idx].2.1 := by
            unfold rectCount
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hsp.1),
              ← Finset.filter_union, hsp.2.1]
          have hc1 : R[idx].2.2 - rectCount π (splitHalf R[idx].1).1 R[idx].2.1 =
              rectCount π (splitHalf R[idx].1).2 R[idx].2.1 := by omega
          rw [hc1]
        · rw [if_neg hev, if_neg hev, if_neg hev, decode_rectCount]
          have hsp := splitHalf_props R[idx].2.1
          have hsum_rc : rectCount π R[idx].1 (splitHalf R[idx].2.1).1 +
              rectCount π R[idx].1 (splitHalf R[idx].2.1).2 = rectCount π R[idx].1 R[idx].2.1 := by
            unfold rectCount
            have hdisj : Disjoint (R[idx].1.filter (fun i => π i ∈ (splitHalf R[idx].2.1).1))
                (R[idx].1.filter (fun i => π i ∈ (splitHalf R[idx].2.1).2)) := by
              rw [Finset.disjoint_left]
              intro i h1 h2
              exact Finset.disjoint_left.mp hsp.1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext i
            conv_rhs => rw [← hsp.2.1]
            simp only [Finset.mem_union, Finset.mem_filter]
            tauto
          have hc1 : R[idx].2.2 - rectCount π R[idx].1 (splitHalf R[idx].2.1).1 =
              rectCount π R[idx].1 (splitHalf R[idx].2.1).2 := by omega
          rw [hc1]
      rw [hgen (List.range R.length) (fun idx h => List.mem_range.mp h)]

      have hrange_fm : ∀ (L : List (Rect m)) (f : Rect m → List (Rect m)),
          (List.range L.length).flatMap (fun idx => match L[idx]? with | none => [] | some a => f a) =
          L.flatMap f := by
        intro L f
        have hmap : L = (List.range L.length).filterMap (fun idx => L[idx]?) := by
          clear f
          induction L with
          | nil => rfl
          | cons a as ih =>
            simp only [List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
              List.getElem?_cons_zero, List.filterMap_map]
            congr 1
        conv_rhs => rw [hmap]
        clear hmap
        induction (List.range L.length) with
        | nil => rfl
        | cons i is ih' =>
          simp only [List.flatMap_cons, List.filterMap_cons]
          cases L[i]? <;> simp [ih']
      exact hrange_fm R _
    refine ⟨fun n' hn' => by rw [hstep_eq n' hn', hstep_eq n hn], ?_⟩
    rw [hstep_eq n hn]

    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_flatMap] at hx
      rcases hx with ⟨r, hr, hxr⟩
      rcases hgood.1 r hr with ⟨_, hru, hrv, _⟩
      by_cases hev : (t % 2 == 0) = true
      · rw [if_pos hev] at hxr
        have hsp := splitHalf_props r.1
        have hpow_u : 2 ^ (d - (t + 1) / 2) = 2 ^ (d - (t + 1 + 1) / 2 + 1) := by
          have : t % 2 = 0 := by simpa using hev
          congr 1; omega
        have hpow_v : d - (t + 1) / 2 = d - t / 2 := by
          have : t % 2 = 0 := by simpa using hev
          omega
        have hhu := half_le_pow (hpow_u ▸ hru)
        rcases List.mem_append.mp hxr with h0 | h1
        · split_ifs at h0 with hp0 <;> simp at h0
          subst h0; dsimp only; exact ⟨hp0, by omega, by rw [hpow_v]; exact hrv, rfl⟩
        · split_ifs at h1 with hp1 <;> simp at h1
          subst h1; dsimp only; exact ⟨hp1, by omega, by rw [hpow_v]; exact hrv, rfl⟩
      · rw [if_neg hev] at hxr
        have hsp := splitHalf_props r.2.1
        have hpow_v : 2 ^ (d - t / 2) = 2 ^ (d - (t + 1) / 2 + 1) := by
          have : t % 2 = 1 := by
            have := Nat.mod_two_eq_zero_or_one t
            rcases this with h0 | h1
            · exfalso; exact hev (by simp [h0])
            · exact h1
          congr 1; omega
        have hpow_u : d - (t + 1 + 1) / 2 = d - (t + 1) / 2 := by
          have : t % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
            · exfalso; exact hev (by simp [h0])
            · exact h1
          omega
        have hhv := half_le_pow (hpow_v ▸ hrv)
        rcases List.mem_append.mp hxr with h0 | h1
        · split_ifs at h0 with hp0 <;> simp at h0
          subst h0; dsimp only; exact ⟨hp0, by rw [hpow_u]; exact hru, by omega, rfl⟩
        · split_ifs at h1 with hp1 <;> simp at h1
          subst h1; dsimp only; exact ⟨hp1, by rw [hpow_u]; exact hru, by omega, rfl⟩
    · intro i
      rcases hgood.2.1 i with ⟨r, hr, hiU, hpiV⟩
      by_cases hev : (t % 2 == 0) = true
      · have hsp := splitHalf_props r.1
        rw [← hsp.2.1, Finset.mem_union] at hiU
        rcases hiU with h0 | h1
        · have hc0 : 0 < rectCount π (splitHalf r.1).1 r.2.1 :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨h0, hpiV⟩⟩
          refine ⟨((splitHalf r.1).1, r.2.1, rectCount π (splitHalf r.1).1 r.2.1), ?_, h0, hpiV⟩
          rw [List.mem_flatMap]
          refine ⟨r, hr, ?_⟩
          rw [if_pos hev]; simp [hc0]
        · have hc1 : 0 < rectCount π (splitHalf r.1).2 r.2.1 :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨h1, hpiV⟩⟩
          refine ⟨((splitHalf r.1).2, r.2.1, rectCount π (splitHalf r.1).2 r.2.1), ?_, h1, hpiV⟩
          rw [List.mem_flatMap]
          refine ⟨r, hr, ?_⟩
          rw [if_pos hev]; simp [hc1]
      · have hsp := splitHalf_props r.2.1
        rw [← hsp.2.1, Finset.mem_union] at hpiV
        rcases hpiV with h0 | h1
        · have hc0 : 0 < rectCount π r.1 (splitHalf r.2.1).1 :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiU, h0⟩⟩
          refine ⟨(r.1, (splitHalf r.2.1).1, rectCount π r.1 (splitHalf r.2.1).1), ?_, hiU, h0⟩
          rw [List.mem_flatMap]
          refine ⟨r, hr, ?_⟩
          rw [if_neg hev]; simp [hc0]
        · have hc1 : 0 < rectCount π r.1 (splitHalf r.2.1).2 :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiU, h1⟩⟩
          refine ⟨(r.1, (splitHalf r.2.1).2, rectCount π r.1 (splitHalf r.2.1).2), ?_, hiU, h1⟩
          rw [List.mem_flatMap]
          refine ⟨r, hr, ?_⟩
          rw [if_neg hev]; simp [hc1]
    ·
      have hsum_fm : ∀ (L : List (Rect m)),
          (∀ r ∈ L, r.2.2 = rectCount π r.1 r.2.1) →
          ((L.flatMap (fun r =>
            if t % 2 == 0 then
              let p := splitHalf r.1
              let c0 := rectCount π p.1 r.2.1
              let c1 := rectCount π p.2 r.2.1
              (if 0 < c0 then [(p.1, r.2.1, c0)] else []) ++ (if 0 < c1 then [(p.2, r.2.1, c1)] else [])
            else
              let p := splitHalf r.2.1
              let c0 := rectCount π r.1 p.1
              let c1 := rectCount π r.1 p.2
              (if 0 < c0 then [(r.1, p.1, c0)] else []) ++ (if 0 < c1 then [(r.1, p.2, c1)] else []))).map (fun x => x.2.2)).sum =
          (L.map (fun x => x.2.2)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons r rs ihL =>
          intro hL
          have hrc := hL r List.mem_cons_self
          have hrest := ihL (fun x hx => hL x (List.mem_cons_of_mem _ hx))
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hrest]
          congr 1
          by_cases hev : (t % 2 == 0) = true
          · rw [if_pos hev]
            have hsp := splitHalf_props r.1
            have hadd : rectCount π (splitHalf r.1).1 r.2.1 + rectCount π (splitHalf r.1).2 r.2.1 = r.2.2 := by
              rw [hrc]; unfold rectCount
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hsp.1),
                ← Finset.filter_union, hsp.2.1]
            simp only [List.map_append, List.sum_append]
            split_ifs <;> simp <;> omega
          · rw [if_neg hev]
            have hsp := splitHalf_props r.2.1
            have hadd : rectCount π r.1 (splitHalf r.2.1).1 + rectCount π r.1 (splitHalf r.2.1).2 = r.2.2 := by
              rw [hrc]; unfold rectCount
              have hdisj : Disjoint (r.1.filter (fun i => π i ∈ (splitHalf r.2.1).1))
                  (r.1.filter (fun i => π i ∈ (splitHalf r.2.1).2)) := by
                rw [Finset.disjoint_left]
                intro i h1 h2
                exact Finset.disjoint_left.mp hsp.1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
              rw [← Finset.card_union_of_disjoint hdisj]
              have heq : (r.1.filter (fun i => π i ∈ (splitHalf r.2.1).1) ∪
                  r.1.filter (fun i => π i ∈ (splitHalf r.2.1).2)) = r.1.filter (fun i => π i ∈ r.2.1) := by
                ext i; conv_rhs => rw [← hsp.2.1]
                simp only [Finset.mem_union, Finset.mem_filter]; tauto
              rw [heq]
            simp only [List.map_append, List.sum_append]
            split_ifs <;> simp <;> omega
      rw [hsum_fm R (fun r hr => (hgood.1 r hr).2.2.2), hgood.2.2]

private noncomputable def decodeAlgo (m s : Nat) (h : List Nat) : Perm m :=
  let d := Nat.clog 2 s
  let R := parseHalfSteps m s h (2 * d)
  letI : Decidable (∃ π : Perm m, ∀ i : Fin m, ∃ x ∈ R, i ∈ x.1 ∧ π i ∈ x.2.1) := Classical.propDecidable _
  if hex : ∃ π : Perm m, ∀ i : Fin m, ∃ x ∈ R, i ∈ x.1 ∧ π i ∈ x.2.1 then
    Classical.choose hex
  else
    Equiv.refl _

private lemma decodeAlgo_correct {m s : Nat} (hm : 0 < m) (hs : 0 < s) (π : Perm m) :
    let k := (m + s - 1) / s
    let d := Nat.clog 2 s
    let n := k ^ 2 + 2 * m * d
    decodeAlgo m s (runHist (askAlgo m s) n π) = π := by
  intro k d n
  have hn : k * k + (2 * d) * m ≤ n := by
    dsimp only [n]; rw [sq, show (2 * d) * m = 2 * m * d by ring]
  have hgood := (halfSteps_good hm hs π (2 * d) le_rfl n hn).2
  set R := parseHalfSteps m s (runHist (askAlgo m s) n π) (2 * d)
  have hex : ∃ σ : Perm m, ∀ i : Fin m, ∃ x ∈ R, i ∈ x.1 ∧ σ i ∈ x.2.1 := ⟨π, hgood.2.1⟩
  unfold decodeAlgo
  dsimp only [d]
  rw [dif_pos hex]
  set σ := Classical.choose hex
  have hσ : ∀ i : Fin m, ∃ x ∈ R, i ∈ x.1 ∧ σ i ∈ x.2.1 := Classical.choose_spec hex

  apply Equiv.ext
  intro i
  rcases hσ i with ⟨x, hxR, hi1, hσi2⟩
  rcases hgood.1 x hxR with ⟨hpos, hu1, hv1, hrc⟩
  have hhu : x.1.card ≤ 1 := by
    have : d - (2 * d + 1) / 2 = 0 := by omega
    rw [this, pow_zero] at hu1; exact hu1
  have hhv : x.2.1.card ≤ 1 := by
    have : d - (2 * d) / 2 = 0 := by omega
    rw [this, pow_zero] at hv1; exact hv1
  rw [hrc] at hpos
  rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
  rcases Finset.mem_filter.mp hj with ⟨hj1, hπj2⟩
  have hij : i = j := Finset.card_le_one.mp hhu i hi1 j hj1
  have hveq : σ i = π j := Finset.card_le_one.mp hhv (σ i) hσi2 (π j) hπj2
  rw [hij] at hveq ⊢
  exact hveq

private lemma lower_bound_of_aux {m b n : Nat} (_hm : 0 < m) (_hb : 2 ≤ b)
    (ask : List Nat → Probe m) (decode : List Nat → Perm m)
    (hw : ∀ h, width (ask h) ≤ b) (hdec : ∀ π : Perm m, decode (runHist ask n π) = π) :
    m * (m - 1) ≤ 2 * n * (b / 2) * ((b + 1) / 2) ∧ Nat.factorial m ≤ (min m (b / 2) + 2) ^ n := by
  refine ⟨adversary_lower_bound ask decode hw hdec, ?_⟩
  have hinj : Function.Injective (fun π : Perm m => runHist ask n π) := by
    intro π₁ π₂ heq
    dsimp only at heq
    have e1 := hdec π₁
    have e2 := hdec π₂
    rw [heq] at e1
    exact e1.symm.trans e2
  have hcard_eq : (Finset.univ.image (fun π : Perm m => runHist ask n π)).card = Nat.factorial m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard_eq]
  exact hist_image_card_le ask hw n

private lemma min_pos_of_pos_ge2 {m b : Nat} (hm : 0 < m) (hb : 2 ≤ b) : 0 < min m (b / 2) := by
  omega

theorem main_proof :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (m b : Nat), 0 < m → 2 ≤ b →
      let Perm := Equiv.Perm (Fin m)
      let Probe := (Fin m → Fin 4) × (Fin m → Fin 4)
      let width := fun (q : Probe) =>
        (Finset.univ.filter (fun i => q.1 i ≠ 3)).card +
        (Finset.univ.filter (fun i => q.2 i ≠ 3)).card
      let fits := fun (a : Fin 4) (s : Bool) => a = 3 ∨ a = (if s then 1 else 2)
      let ans := fun (π : Perm) (q : Probe) =>
        (Finset.univ.filter (fun s : Fin m → Bool =>
          ∀ i, fits (q.1 i) (s i) ∧ fits (q.2 (π i)) (s i))).card
      let learns := fun (n : Nat) (plus : Bool) =>
        ∃ (ask : List Nat → Probe) (decode : List Nat → Perm),
          (∀ h, width (ask h) ≤ b ∧ (plus = true → ∀ i,
            ((ask h).1 i = 3 ∨ (ask h).1 i = 1) ∧
            ((ask h).2 i = 3 ∨ (ask h).2 i = 1))) ∧
          ∀ π : Perm, decode ((List.range n).foldl (fun h _ => h ++ [ans π (ask h)]) []) = π
      let s := min m (b / 2)
      (∀ n : Nat, learns n false →
        m*(m-1) ≤ 2*n*(b/2)*((b+1)/2) ∧ Nat.factorial m ≤ (s+2)^n) ∧
      learns (((m+s-1)/s)^2 + 2*m*Nat.clog 2 s) true := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro m b hm hb
  set s := min m (b / 2)
  have hs : 0 < s := min_pos_of_pos_ge2 hm hb
  have hwidth_eq : ∀ q : Probe m,
      (Finset.univ.filter (fun i => q.1 i ≠ 3)).card +
      (Finset.univ.filter (fun i => q.2 i ≠ 3)).card =
      PEqualNP.Outside.L_lib_1846_aux.width q := by
    intro q; unfold PEqualNP.Outside.L_lib_1846_aux.width
    congr 1 <;> (congr 1; ext i; simp)
  have hans_eq : ∀ (π : Perm m) (q : Probe m),
      (Finset.univ.filter (fun s : Fin m → Bool =>
        ∀ i, (q.1 i = 3 ∨ q.1 i = (if s i then 1 else 2)) ∧
             (q.2 (π i) = 3 ∨ q.2 (π i) = (if s i then 1 else 2)))).card =
      PEqualNP.Outside.L_lib_1846_aux.ans π q := by
    intro π q; unfold PEqualNP.Outside.L_lib_1846_aux.ans PEqualNP.Outside.L_lib_1846_aux.fits
    congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply forall_congr'; intro i; cases s i <;> simp
  constructor
  · intro n hlearn
    rcases hlearn with ⟨ask, decode, hvalid, hdec⟩
    have hw : ∀ h, PEqualNP.Outside.L_lib_1846_aux.width (ask h) ≤ b := fun h => by
      have hv := (hvalid h).1
      dsimp only at hv
      rw [← hwidth_eq]; exact hv
    have hdec' : ∀ π : Perm m, decode (runHist ask n π) = π := fun π => by
      have h := hdec π
      dsimp only at h
      unfold runHist
      simp_rw [← hans_eq]
      exact h
    exact lower_bound_of_aux hm hb ask decode hw hdec'
  · refine ⟨askAlgo m s, decodeAlgo m s, ?_, ?_⟩
    · intro h
      have hv := askAlgo_valid hm hb h
      dsimp only at hv ⊢
      refine ⟨?_, fun _ => hv.2⟩
      rw [hwidth_eq]; exact hv.1
    · intro π
      have h := decodeAlgo_correct hm hs π
      dsimp only at h ⊢
      unfold runHist at h
      simp_rw [← hans_eq] at h
      exact h

end PEqualNP.Outside.L_lib_1846_aux

theorem PEqualNP.Outside.L_lib_1846 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m b : Nat), 0 < m → 2 ≤ b →
  let Perm := Equiv.Perm (Fin m)
  let Probe := (Fin m → Fin 4) × (Fin m → Fin 4)
  let width := fun (q : Probe) =>
    (Finset.univ.filter (fun i => q.1 i ≠ 3)).card +
    (Finset.univ.filter (fun i => q.2 i ≠ 3)).card
  let fits := fun (a : Fin 4) (s : Bool) => a = 3 ∨ a = (if s then 1 else 2)
  let ans := fun (π : Perm) (q : Probe) =>
    (Finset.univ.filter (fun s : Fin m → Bool =>
      ∀ i, fits (q.1 i) (s i) ∧ fits (q.2 (π i)) (s i))).card
  let learns := fun (n : Nat) (plus : Bool) =>
    ∃ (ask : List Nat → Probe) (decode : List Nat → Perm),
      (∀ h, width (ask h) ≤ b ∧ (plus = true → ∀ i,
        ((ask h).1 i = 3 ∨ (ask h).1 i = 1) ∧
        ((ask h).2 i = 3 ∨ (ask h).2 i = 1))) ∧
      ∀ π : Perm, decode ((List.range n).foldl (fun h _ => h ++ [ans π (ask h)]) []) = π
  let s := min m (b / 2)
  (∀ n : Nat, learns n false →
    m*(m-1) ≤ 2*n*(b/2)*((b+1)/2) ∧ Nat.factorial m ≤ (s+2)^n) ∧
  learns (((m+s-1)/s)^2 + 2*m*Nat.clog 2 s) true) :=
  PEqualNP.Outside.L_lib_1846_aux.main_proof
