import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2337

private lemma fin4_no_cover :
    ∀ f : Fin 4 → Fin 4, (∀ p, f p ≠ p) → ∃ p r : Fin 4, p ≠ r ∧ f p ≠ r ∧ f r ≠ p := by
  intro f hf
  by_contra h
  have hcov : ∀ p r : Fin 4, p ≠ r → f p = r ∨ f r = p := by
    intro p r hne
    by_cases h1 : f p = r
    · exact Or.inl h1
    · by_cases h2 : f r = p
      · exact Or.inr h2
      · exact (h ⟨p, r, hne, h1, h2⟩).elim
  have h01 := hcov 0 1 (by decide)
  have h02 := hcov 0 2 (by decide)
  have h03 := hcov 0 3 (by decide)
  have h12 := hcov 1 2 (by decide)
  have h13 := hcov 1 3 (by decide)
  have h23 := hcov 2 3 (by decide)
  rcases h01 with h1 | h1 <;> rcases h02 with h2 | h2 <;> rcases h03 with h3 | h3 <;>
    rcases h12 with h4 | h4 <;> rcases h13 with h5 | h5 <;> rcases h23 with h6 | h6 <;>
    simp_all

private lemma forward_criterion (n K : Nat) (hn : 4 ≤ n) (R : Finset (Fin n))
    (m : Fin n → Nat)
    (N : Nat) (bound : Fin N → Fin N → Option Int)
    (src dst : (i : Fin n) → Fin (m i) → Fin N) (shift : (i : Fin n) → Fin (m i) → Int)
    (hm_pos : ∀ i, 0 < m i)
    (hm_one : ∀ i, i ∉ R → m i = 1)
    (henc : ∀ z : Fin n → Int,
      ((∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (K : Int)) ↔
      ∃ H : Fin N → Int,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)) :
    K = 0 ∨ n < 2 * (K + 1) ∨ (Finset.univ \ R).card ≤ 3 := by
  by_contra hnot
  have hK_ne : K ≠ 0 := fun h => hnot (Or.inl h)
  have h2K_le : 2 * (K + 1) ≤ n := by
    by_contra h; exact hnot (Or.inr (Or.inl (by omega)))
  have hS_gt : 3 < (Finset.univ \ R).card := by
    by_contra h; exact hnot (Or.inr (Or.inr (by omega)))
  have hK_pos : 1 ≤ K := by omega
  let S : Finset (Fin n) := Finset.univ \ R
  have hS_ge4 : 4 ≤ S.card := by dsimp [S]; omega
  obtain ⟨T4, hT4_sub, hT4_card⟩ := Finset.exists_subset_card_eq hS_ge4
  have he4 : Fintype.card T4 = 4 := by simpa using hT4_card
  let e4 : Fin 4 ≃ T4 := (Fintype.equivFinOfCardEq he4).symm
  let a : Fin 4 → Fin n := fun r => (e4 r).val
  have ha_inj : Function.Injective a := fun r₁ r₂ h => e4.injective (Subtype.ext h)
  have ha_mem_T4 : ∀ r, a r ∈ T4 := fun r => (e4 r).property
  have ha_not_R : ∀ r, a r ∉ R := fun r => (Finset.mem_sdiff.mp (hT4_sub (ha_mem_T4 r))).2
  have ha_m1 : ∀ r, m (a r) = 1 := fun r => hm_one (a r) (ha_not_R r)
  let Rest : Finset (Fin n) := Finset.univ \ T4
  have hRest_card : Rest.card = n - 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T4), Finset.card_univ, Fintype.card_fin, hT4_card]
  have hKm1_le1 : K - 1 ≤ Rest.card := by omega
  obtain ⟨Apos, hApos_sub, hApos_card⟩ := Finset.exists_subset_card_eq hKm1_le1
  have hKm1_le2 : K - 1 ≤ (Rest \ Apos).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hApos_sub, hApos_card]; omega
  obtain ⟨Aneg, hAneg_sub, hAneg_card⟩ := Finset.exists_subset_card_eq hKm1_le2
  have hAneg_sub_Rest : Aneg ⊆ Rest := Finset.Subset.trans hAneg_sub Finset.sdiff_subset
  have hApos_disj_Aneg : Disjoint Apos Aneg := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp (hAneg_sub hx')).2 hx
  have hApos_not_a : ∀ r, a r ∉ Apos := fun r h => (Finset.mem_sdiff.mp (hApos_sub h)).2 (ha_mem_T4 r)
  have hAneg_not_a : ∀ r, a r ∉ Aneg := fun r h => (Finset.mem_sdiff.mp (hAneg_sub_Rest h)).2 (ha_mem_T4 r)
  let bg : Fin n → Int := fun i => if i ∈ Apos then 1 else if i ∈ Aneg then -1 else 0
  let mkZ : (Fin 4 → Int) → (Fin n → Int) := fun x i =>
    if h : i ∈ T4 then x (e4.symm ⟨i, h⟩) else bg i
  have hmkZ_a : ∀ x r, mkZ x (a r) = x r := by
    intro x r
    dsimp [mkZ]
    rw [dif_pos (ha_mem_T4 r)]
    have : (⟨a r, ha_mem_T4 r⟩ : T4) = e4 r := rfl
    rw [this, Equiv.symm_apply_apply]
  have hmkZ_out : ∀ x i, i ∉ T4 → mkZ x i = bg i := by
    intro x i hi
    dsimp [mkZ]
    rw [dif_neg hi]
  have hbg_sum : ∑ i ∈ Rest, bg i = 0 := by
    have h1 : ∑ i ∈ Rest, bg i = ∑ i ∈ Apos, bg i + ∑ i ∈ Rest \ Apos, bg i :=
      (Finset.sum_sdiff hApos_sub).symm.trans (add_comm _ _)
    have h2 : ∑ i ∈ Rest \ Apos, bg i = ∑ i ∈ Aneg, bg i + ∑ i ∈ (Rest \ Apos) \ Aneg, bg i :=
      (Finset.sum_sdiff hAneg_sub).symm.trans (add_comm _ _)
    have hp : ∑ i ∈ Apos, bg i = (Apos.card : Int) := by
      have : ∑ i ∈ Apos, bg i = ∑ _i ∈ Apos, (1 : Int) := Finset.sum_congr rfl (fun i hi => by simp [bg, hi])
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hn' : ∑ i ∈ Aneg, bg i = -(Aneg.card : Int) := by
      have : ∑ i ∈ Aneg, bg i = ∑ _i ∈ Aneg, (-1 : Int) := Finset.sum_congr rfl (fun i hi => by
        have hnp : i ∉ Apos := Finset.disjoint_right.mp hApos_disj_Aneg hi
        simp [bg, hnp, hi])
      rw [this, Finset.sum_const, nsmul_eq_mul]; ring
    have hz : ∑ i ∈ (Rest \ Apos) \ Aneg, bg i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h1' := Finset.mem_sdiff.mp hi
      have h2' := Finset.mem_sdiff.mp h1'.1
      simp [bg, h2'.2, h1'.2]
    rw [h1, h2, hp, hn', hz, hApos_card, hAneg_card]
    ring
  have hbg_pos : ∑ i ∈ Rest, max 0 (bg i) = ((K - 1 : Nat) : Int) := by
    have h1 : ∑ i ∈ Rest, max 0 (bg i) = ∑ i ∈ Apos, max 0 (bg i) + ∑ i ∈ Rest \ Apos, max 0 (bg i) :=
      (Finset.sum_sdiff hApos_sub).symm.trans (add_comm _ _)
    have hp : ∑ i ∈ Apos, max 0 (bg i) = (Apos.card : Int) := by
      have : ∑ i ∈ Apos, max 0 (bg i) = ∑ _i ∈ Apos, (1 : Int) :=
        Finset.sum_congr rfl (fun i hi => by simp [bg, hi])
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrest0 : ∑ i ∈ Rest \ Apos, max 0 (bg i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hnp : i ∉ Apos := (Finset.mem_sdiff.mp hi).2
      dsimp [bg]; rw [if_neg hnp]
      split_ifs <;> omega
    rw [h1, hp, hrest0, hApos_card, add_zero]
  have hsum_mkZ : ∀ x, ∑ i : Fin n, mkZ x i = ∑ r : Fin 4, x r := by
    intro x
    have hsplit : ∑ i : Fin n, mkZ x i = ∑ i ∈ T4, mkZ x i + ∑ i ∈ Rest, mkZ x i := by
      have := (Finset.sum_sdiff (Finset.subset_univ T4) (f := mkZ x)).symm
      rw [add_comm] at this
      exact this
    have hT4_sum : ∑ i ∈ T4, mkZ x i = ∑ r : Fin 4, x r := by
      refine Finset.sum_bij (fun i hi => e4.symm ⟨i, hi⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have := e4.symm.injective h
        exact congrArg Subtype.val this
      · intro r _
        exact ⟨a r, ha_mem_T4 r, e4.symm_apply_apply r⟩
      · intro i hi
        dsimp [mkZ]; rw [dif_pos hi]
    have hRest_sum : ∑ i ∈ Rest, mkZ x i = 0 := by
      have : ∑ i ∈ Rest, mkZ x i = ∑ i ∈ Rest, bg i :=
        Finset.sum_congr rfl (fun i hi => hmkZ_out x i (Finset.mem_sdiff.mp hi).2)
      rw [this, hbg_sum]
    rw [hsplit, hT4_sum, hRest_sum, add_zero]
  have hpos_mkZ : ∀ x, ∑ i : Fin n, max 0 (mkZ x i) = ((K - 1 : Nat) : Int) + ∑ r : Fin 4, max 0 (x r) := by
    intro x
    have hsplit : ∑ i : Fin n, max 0 (mkZ x i) = ∑ i ∈ T4, max 0 (mkZ x i) + ∑ i ∈ Rest, max 0 (mkZ x i) := by
      have := (Finset.sum_sdiff (Finset.subset_univ T4) (f := fun i => max 0 (mkZ x i))).symm
      rw [add_comm] at this
      exact this
    have hT4_sum : ∑ i ∈ T4, max 0 (mkZ x i) = ∑ r : Fin 4, max 0 (x r) := by
      refine Finset.sum_bij (fun i hi => e4.symm ⟨i, hi⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        exact congrArg Subtype.val (e4.symm.injective h)
      · intro r _
        exact ⟨a r, ha_mem_T4 r, e4.symm_apply_apply r⟩
      · intro i hi
        dsimp [mkZ]; rw [dif_pos hi]
    have hRest_sum : ∑ i ∈ Rest, max 0 (mkZ x i) = ((K - 1 : Nat) : Int) := by
      have : ∑ i ∈ Rest, max 0 (mkZ x i) = ∑ i ∈ Rest, max 0 (bg i) :=
        Finset.sum_congr rfl (fun i hi => by rw [hmkZ_out x i (Finset.mem_sdiff.mp hi).2])
      rw [this, hbg_pos]
    rw [hsplit, hT4_sum, hRest_sum, add_comm]
  have hok_mkZ : ∀ x : Fin 4 → Int,
      (∀ r, (x r).natAbs ≤ 1) → (∑ r, x r = 0) → (∑ r, max 0 (x r) ≤ 1) →
      ((∀ i, (mkZ x i).natAbs ≤ 1) ∧ (∑ i, mkZ x i) = 0 ∧ (∑ i, max 0 (mkZ x i)) ≤ (K : Int)) := by
    intro x hx1 hx0 hxp
    refine ⟨fun i => ?_, by rw [hsum_mkZ, hx0], by rw [hpos_mkZ]; omega⟩
    by_cases hi : i ∈ T4
    · dsimp [mkZ]; rw [dif_pos hi]; exact hx1 _
    · rw [hmkZ_out x i hi]; dsimp [bg]; split_ifs <;> decide
  let j0 : ∀ r : Fin 4, Fin (m (a r)) := fun r => ⟨0, hm_pos (a r)⟩
  let u : Fin 4 → Fin N := fun r => src (a r) (j0 r)
  let v : Fin 4 → Fin N := fun r => dst (a r) (j0 r)
  let c : Fin 4 → Int := fun r => shift (a r) (j0 r)
  let Feas : (Fin N → Int) → Prop := fun H =>
    (∀ x y w, bound x y = some w → H y - H x ≤ w) ∧
    ∀ i, i ∉ T4 → ∀ j, bg i = shift i j + H (dst i j) - H (src i j)
  have hFeas_mkZ : ∀ H : Fin N → Int, Feas H →
      let x := fun r : Fin 4 => c r + H (v r) - H (u r)
      (∀ r, (x r).natAbs ≤ 1) ∧ (∑ r, x r = 0) ∧ (∑ r, max 0 (x r) ≤ 1) := by
    intro H hF x
    have hok : (∀ i, (mkZ x i).natAbs ≤ 1) ∧ (∑ i, mkZ x i) = 0 ∧ (∑ i, max 0 (mkZ x i)) ≤ (K : Int) := by
      rw [henc (mkZ x)]
      refine ⟨H, hF.1, fun i j => ?_⟩
      by_cases hi : i ∈ T4
      · let r := e4.symm ⟨i, hi⟩
        have hia : a r = i := by simp [a, r]
        have heq_rhs : ∀ (i' : Fin n) (heq : a r = i') (j' : Fin (m i')),
            shift (a r) (j0 r) + H (dst (a r) (j0 r)) - H (src (a r) (j0 r)) =
            shift i' j' + H (dst i' j') - H (src i' j') := by
          intro i' heq j'; subst heq
          have hmi1 : m (a r) = 1 := hm_one (a r) (Finset.mem_sdiff.mp (hT4_sub (e4 r).property)).2
          have : j0 r = j' := Fin.ext (by have := j'.isLt; dsimp [j0]; omega)
          rw [this]
        dsimp [mkZ]; rw [dif_pos hi]
        exact heq_rhs i hia j
      · rw [hmkZ_out x i hi]
        exact hF.2 i hi j
    refine ⟨fun r => ?_, ?_, ?_⟩
    · have := hok.1 (a r); rwa [hmkZ_a] at this
    · have := hok.2.1; rwa [hsum_mkZ] at this
    · have := hok.2.2; rw [hpos_mkZ] at this; omega
  have hFeas_shift : ∀ (H : Fin N → Int) (t : Int), Feas H → Feas (fun w => H w + t) := by
    intro H t ⟨hb, hfr⟩
    refine ⟨fun x y w h => by linarith [hb x y w h], fun i hi j => by linarith [hfr i hi j]⟩
  have hFeas_min : ∀ H₁ H₂ : Fin N → Int, Feas H₁ → Feas H₂ → Feas (fun w => min (H₁ w) (H₂ w)) := by
    intro H₁ H₂ ⟨hb1, hfr1⟩ ⟨hb2, hfr2⟩
    refine ⟨fun x y w h => ?_, fun i hi j => ?_⟩
    · have h1 := hb1 x y w h; have h2 := hb2 x y w h
      simp only [min_def]; split_ifs <;> omega
    · have h1 := hfr1 i hi j; have h2 := hfr2 i hi j
      simp only [min_def]; split_ifs <;> omega
  have hFeas_max : ∀ H₁ H₂ : Fin N → Int, Feas H₁ → Feas H₂ → Feas (fun w => max (H₁ w) (H₂ w)) := by
    intro H₁ H₂ ⟨hb1, hfr1⟩ ⟨hb2, hfr2⟩
    refine ⟨fun x y w h => ?_, fun i hi j => ?_⟩
    · have h1 := hb1 x y w h; have h2 := hb2 x y w h
      simp only [max_def]; split_ifs <;> omega
    · have h1 := hfr1 i hi j; have h2 := hfr2 i hi j
      simp only [max_def]; split_ifs <;> omega
  have hH0_ex : ∃ H0 : Fin N → Int, Feas H0 ∧ ∀ r, c r + H0 (v r) - H0 (u r) = 0 := by
    have h0ok := hok_mkZ (fun _ => 0) (fun _ => by decide) (by simp) (by simp)
    obtain ⟨H0, hb0, hr0⟩ := (henc (mkZ (fun _ => 0))).mp h0ok
    refine ⟨H0, ⟨hb0, fun i hi j => by simpa [hmkZ_out _ i hi] using hr0 i j⟩, fun r => ?_⟩
    have := hr0 (a r) (j0 r)
    rw [hmkZ_a (fun _ => 0) r] at this
    dsimp [c, u, v]; linarith
  obtain ⟨H0, hH0_feas, hH0_zero⟩ := hH0_ex
  have hA_ex : ∀ p q : Fin 4, p ≠ q →
      ∃ A : Fin N → Int, (∀ w, A w = 0 ∨ A w = 1) ∧ Feas (fun w => H0 w + A w) ∧
        A (u p) = 0 ∧ A (v p) = 1 ∧ A (u q) = 1 ∧ A (v q) = 0 := by
    intro p q hpq
    let dip : Fin 4 → Int := fun r => if r = p then 1 else if r = q then -1 else 0
    have hdip_ok : (∀ r, (dip r).natAbs ≤ 1) ∧ ∑ r, dip r = 0 ∧ ∑ r, max 0 (dip r) ≤ 1 := by
      refine ⟨fun r => by dsimp [dip]; split_ifs <;> decide, ?_, ?_⟩
      · have h1 : ∑ r : Fin 4, dip r = dip p + (dip q + ∑ r ∈ (Finset.univ.erase p).erase q, dip r) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        have hrest : ∑ r ∈ (Finset.univ.erase p).erase q, dip r = 0 := by
          apply Finset.sum_eq_zero; intro r hr
          have hne1 := (Finset.mem_erase.mp hr).1
          have hne2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [dip, hne1, hne2]
        rw [h1, hrest]; simp [dip, hpq.symm]
      · have h1 : ∑ r : Fin 4, max 0 (dip r) = max 0 (dip p) + ∑ r ∈ Finset.univ.erase p, max 0 (dip r) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
        have hrest : ∑ r ∈ Finset.univ.erase p, max 0 (dip r) = 0 := by
          apply Finset.sum_eq_zero; intro r hr
          have hne := (Finset.mem_erase.mp hr).1
          dsimp [dip]; rw [if_neg hne]; split_ifs <;> omega
        rw [h1, hrest]; simp [dip]
    obtain ⟨Hpq, hbpq, hrpq⟩ := (henc (mkZ dip)).mp (hok_mkZ dip hdip_ok.1 hdip_ok.2.1 hdip_ok.2.2)
    have hFpq : Feas Hpq := ⟨hbpq, fun i hi j => by simpa [hmkZ_out _ i hi] using hrpq i j⟩
    let d := Hpq (u p) - H0 (u p)
    let Hcl : Fin N → Int := fun w => max (min (Hpq w) (H0 w + (d + 1))) (H0 w + d)
    have hFcl : Feas Hcl :=
      hFeas_max _ _ (hFeas_min _ _ hFpq (hFeas_shift H0 (d + 1) hH0_feas)) (hFeas_shift H0 d hH0_feas)
    let A : Fin N → Int := fun w => Hcl w - (H0 w + d)
    have hA_bin : ∀ w, A w = 0 ∨ A w = 1 := by
      intro w; dsimp [A, Hcl]; simp only [min_def, max_def]; split_ifs <;> omega
    have hFA : Feas (fun w => H0 w + A w) := by
      have heq : (fun w => H0 w + A w) = (fun w => Hcl w + (-d)) := by funext w; dsimp [A]; ring
      rw [heq]; exact hFeas_shift Hcl (-d) hFcl
    have hdiff_r : ∀ r, c r + (H0 (v r) + A (v r)) - (H0 (u r) + A (u r)) = A (v r) - A (u r) := by
      intro r; linarith [hH0_zero r]
    have hAp_u : A (u p) = 0 := by
      dsimp [A, Hcl, d]; simp only [min_def, max_def]; split_ifs <;> omega
    have hvp_eq : Hpq (v p) = H0 (v p) + d + 1 := by
      have h1 := hrpq (a p) (j0 p); rw [hmkZ_a] at h1
      have hdip_p : dip p = 1 := by simp [dip]
      have h2 := hH0_zero p
      dsimp [d, u, v, c] at h1 h2 ⊢; linarith
    have hAp_v : A (v p) = 1 := by
      dsimp [A, Hcl]; rw [hvp_eq]; simp only [min_def, max_def]; split_ifs <;> omega
    have hA_other : ∀ r, r ≠ p → r ≠ q → A (v r) - A (u r) = 0 := by
      intro r hrp hrq
      have h1 := hrpq (a r) (j0 r); rw [hmkZ_a] at h1
      have hdip_r : dip r = 0 := by simp [dip, hrp, hrq]
      have h2 := hH0_zero r
      have heq_uv : Hpq (v r) - H0 (v r) = Hpq (u r) - H0 (u r) := by
        dsimp [u, v, c] at h1 h2 ⊢; linarith
      dsimp [A, Hcl]; simp only [min_def, max_def]; split_ifs <;> omega
    have hsumA : ∑ r : Fin 4, (A (v r) - A (u r)) = 0 := by
      have := (hFeas_mkZ _ hFA).2.1
      simpa [hdiff_r] using this
    have hAq_diff : A (v q) - A (u q) = -1 := by
      have h1 : ∑ r : Fin 4, (A (v r) - A (u r)) =
          (A (v p) - A (u p)) + ((A (v q) - A (u q)) +
            ∑ r ∈ (Finset.univ.erase p).erase q, (A (v r) - A (u r))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase p).erase q, (A (v r) - A (u r)) = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        exact hA_other r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1
      rw [h1, hrest, hAp_u, hAp_v] at hsumA; linarith
    have hAq_u : A (u q) = 1 := by
      rcases hA_bin (u q) with h1 | h1 <;> rcases hA_bin (v q) with h2 | h2 <;> omega
    have hAq_v : A (v q) = 0 := by omega
    exact ⟨A, hA_bin, hFA, hAp_u, hAp_v, hAq_u, hAq_v⟩
  have hX_ex : ∀ p : Fin 4, ∃ (X : Fin N → Int) (fp : Fin 4),
      fp ≠ p ∧ (∀ w, X w = 0 ∨ X w = 1) ∧ Feas (fun w => H0 w + X w) ∧
      X (u p) = 0 ∧ X (v p) = 1 ∧ (∀ q, q ≠ p → X (v q) = 0) ∧
      (∀ q, q ≠ p → q ≠ fp → X (u q) = 0) := by
    intro p
    have hpick : ∀ q : Fin 4, ∃ A : Fin N → Int, (∀ w, A w = 0 ∨ A w = 1) ∧ Feas (fun w => H0 w + A w) ∧
        (p ≠ q → A (u p) = 0 ∧ A (v p) = 1 ∧ A (u q) = 1 ∧ A (v q) = 0) := by
      intro q
      by_cases h : p = q
      · exact ⟨fun _ => 0, fun _ => Or.inl rfl, by simpa using hH0_feas, fun hne => (hne h).elim⟩
      · obtain ⟨A, h1, h2, h3, h4, h5, h6⟩ := hA_ex p q h
        exact ⟨A, h1, h2, fun _ => ⟨h3, h4, h5, h6⟩⟩
    choose Afam hAbin hAfeas hAprop using hpick
    let others : Finset (Fin 4) := Finset.univ.erase p
    have hoth_ne : others.Nonempty := by
      by_cases hp0 : p = 0
      · exact ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_univ _⟩⟩
      · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hp0, Finset.mem_univ _⟩⟩
    have hmin_fam : ∀ (J : Finset (Fin 4)), J.Nonempty →
        ∃ X : Fin N → Int, (∀ w, X w = 0 ∨ X w = 1) ∧ Feas (fun w => H0 w + X w) ∧
          ∀ w, (∀ q ∈ J, X w ≤ Afam q w) ∧ ∃ q ∈ J, X w = Afam q w := by
      intro J hJ
      induction J using Finset.induction_on with
      | empty => exact (Finset.not_nonempty_empty hJ).elim
      | @insert q s hq ih =>
        by_cases hs : s.Nonempty
        · obtain ⟨X, hXb, hXF, hXm⟩ := ih hs
          let Y : Fin N → Int := fun w => min (Afam q w) (X w)
          refine ⟨Y, fun w => ?_, ?_, fun w => ?_⟩
          · rcases hAbin q w with h1 | h1 <;> rcases hXb w with h2 | h2 <;>
              dsimp [Y] <;> simp only [min_def] <;> split_ifs <;> omega
          · have heq : (fun w => H0 w + Y w) = (fun w => min (H0 w + Afam q w) (H0 w + X w)) := by
              funext w; dsimp [Y]; simp only [min_def]; split_ifs <;> omega
            rw [heq]; exact hFeas_min _ _ (hAfeas q) hXF
          · constructor
            · intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hrs
              · exact min_le_left _ _
              · exact le_trans (min_le_right _ _) ((hXm w).1 r hrs)
            · by_cases hle : Afam q w ≤ X w
              · exact ⟨q, Finset.mem_insert_self q s, min_eq_left hle⟩
              · obtain ⟨r, hrs, hrw⟩ := (hXm w).2
                exact ⟨r, Finset.mem_insert_of_mem hrs, by dsimp [Y]; rw [min_eq_right (by omega), hrw]⟩
        · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hs0
          refine ⟨Afam q, hAbin q, hAfeas q, fun w => ⟨?_, ⟨q, Finset.mem_insert_self q ∅, rfl⟩⟩⟩
          intro r hr; rw [Finset.mem_singleton.mp hr]
    obtain ⟨X, hXb, hXF, hXm⟩ := hmin_fam others hoth_ne
    have hXp_u : X (u p) = 0 := by
      obtain ⟨q, hq, hXq⟩ := (hXm (u p)).2
      have hne : p ≠ q := Ne.symm (Finset.mem_erase.mp hq).1
      rw [hXq]; exact (hAprop q hne).1
    have hXp_v : X (v p) = 1 := by
      obtain ⟨q, hq, hXq⟩ := (hXm (v p)).2
      have hne : p ≠ q := Ne.symm (Finset.mem_erase.mp hq).1
      rw [hXq]; exact (hAprop q hne).2.1
    have hXq_v : ∀ q, q ≠ p → X (v q) = 0 := by
      intro q hqp
      have hq_mem : q ∈ others := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
      have hle := (hXm (v q)).1 q hq_mem
      have hv0 := (hAprop q hqp.symm).2.2.2
      rcases hXb (v q) with h | h <;> omega
    have hdiff_r : ∀ r, c r + (H0 (v r) + X (v r)) - (H0 (u r) + X (u r)) = X (v r) - X (u r) := by
      intro r; linarith [hH0_zero r]
    have hsumX : ∑ r : Fin 4, (X (v r) - X (u r)) = 0 := by
      simpa [hdiff_r] using (hFeas_mkZ _ hXF).2.1
    have hsum_oth : ∑ q ∈ others, X (u q) = 1 := by
      have h1 : ∑ r : Fin 4, (X (v r) - X (u r)) =
          (X (v p) - X (u p)) + ∑ q ∈ others, (X (v q) - X (u q)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
      have h2 : ∑ q ∈ others, (X (v q) - X (u q)) = -(∑ q ∈ others, X (u q)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro q hq
        rw [hXq_v q (Finset.mem_erase.mp hq).1]; ring
      rw [h1, hXp_u, hXp_v, h2] at hsumX; linarith
    have hex_fp : ∃ fp ∈ others, X (u fp) = 1 := by
      by_contra hno
      push_neg at hno
      have hzero : ∑ q ∈ others, X (u q) = 0 := by
        apply Finset.sum_eq_zero; intro q hq
        rcases hXb (u q) with h | h
        · exact h
        · exact (hno q hq h).elim
      omega
    obtain ⟨fp, hfp_mem, hfp_one⟩ := hex_fp
    have hfp_ne : fp ≠ p := (Finset.mem_erase.mp hfp_mem).1
    have huniq : ∀ q, q ≠ p → q ≠ fp → X (u q) = 0 := by
      intro q hqp hqfp
      have hq_mem : q ∈ others := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
      have hsum_rest : ∑ r ∈ others.erase fp, X (u r) = 0 := by
        have := (Finset.add_sum_erase _ (fun r => X (u r)) hfp_mem).symm
        rw [hsum_oth, hfp_one] at this; linarith
      have hnn : ∀ r ∈ others.erase fp, 0 ≤ X (u r) := fun r _ => by
        rcases hXb (u r) with h | h <;> omega
      have hq_in : q ∈ others.erase fp := Finset.mem_erase.mpr ⟨hqfp, hq_mem⟩
      have hle_sum : X (u q) ≤ ∑ r ∈ others.erase fp, X (u r) :=
        Finset.single_le_sum hnn hq_in
      have hge0 : 0 ≤ X (u q) := hnn q hq_in
      omega
    exact ⟨X, fp, hfp_ne, hXb, hXF, hXp_u, hXp_v, hXq_v, huniq⟩
  choose Xfam f hf_ne hXb hXF hXp_u hXp_v hXq_v hX_uniq using hX_ex
  obtain ⟨p, r, hpr, hfp_r, hfr_p⟩ := fin4_no_cover f hf_ne
  let U : Fin N → Int := fun w => max (Xfam p w) (Xfam r w)
  have hFU : Feas (fun w => H0 w + U w) := by
    have heq : (fun w => H0 w + U w) = (fun w => max (H0 w + Xfam p w) (H0 w + Xfam r w)) := by
      funext w; dsimp [U]; simp only [max_def]; split_ifs <;> omega
    rw [heq]; exact hFeas_max _ _ (hXF p) (hXF r)
  have hUp_u : U (u p) = 0 := by
    dsimp [U]; rw [hXp_u p, hX_uniq r p hpr hfr_p.symm]; simp
  have hUp_v : U (v p) = 1 := by
    dsimp [U]; rw [hXp_v p, hXq_v r p hpr]; simp
  have hUr_u : U (u r) = 0 := by
    dsimp [U]; rw [hX_uniq p r hpr.symm hfp_r.symm, hXp_u r]; simp
  have hUr_v : U (v r) = 1 := by
    dsimp [U]; rw [hXq_v p r hpr.symm, hXp_v r]; simp
  have hdiff_q : ∀ q, c q + (H0 (v q) + U (v q)) - (H0 (u q) + U (u q)) = U (v q) - U (u q) := by
    intro q; linarith [hH0_zero q]
  have hposU : ∑ q : Fin 4, max 0 (U (v q) - U (u q)) ≤ 1 := by
    simpa [hdiff_q] using (hFeas_mkZ _ hFU).2.2
  have hsum2 : max 0 (U (v p) - U (u p)) + max 0 (U (v r) - U (u r)) ≤ ∑ q : Fin 4, max 0 (U (v q) - U (u q)) := by
    have hpair : ({p, r} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
    have hle : ∑ q ∈ ({p, r} : Finset (Fin 4)), max 0 (U (v q) - U (u q)) ≤
        ∑ q : Fin 4, max 0 (U (v q) - U (u q)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hpair (fun q _ _ => le_max_left 0 _)
    rw [Finset.sum_pair hpr] at hle
    exact hle
  rw [hUp_u, hUp_v, hUr_u, hUr_v] at hsum2
  omega

private lemma six_chain_budget (x0 x1 x2 P M K : Int)
    (hx0 : x0.natAbs ≤ 1) (hx1 : x1.natAbs ≤ 1) (hx2 : x2.natAbs ≤ 1)
    (hbal : P - M = -(x0 + x1 + x2)) :
    P + max 0 x0 + max 0 x1 + max 0 x2 ≤ K ↔
      P ≤ K ∧ P + x0 ≤ K ∧ P + x1 ≤ K ∧ P + x2 ≤ K ∧
      M ≤ K ∧ M - x0 ≤ K ∧ M - x1 ≤ K ∧ M - x2 ≤ K := by
  have hx0' : -1 ≤ x0 ∧ x0 ≤ 1 := by omega
  have hx1' : -1 ≤ x1 ∧ x1 ≤ 1 := by omega
  have hx2' : -1 ≤ x2 ∧ x2 ≤ 1 := by omega
  simp only [max_def]
  split_ifs <;> omega

private lemma chain_mono_bound {L : Nat} (z : Fin L → Int) (h : Fin (L + 1) → Int)
    (hstep : ∀ k : Fin L, h k.castSucc ≤ h k.succ ∧ h k.castSucc + z k ≤ h k.succ) :
    ∑ k : Fin L, max 0 (z k) ≤ h (Fin.last L) - h 0 := by
  induction L with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun k => z k.castSucc) (fun k => h k.castSucc) (fun k => hstep k.castSucc)
    have hlast := hstep (Fin.last m)
    rw [Fin.sum_univ_castSucc]
    have h2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have h0eq : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [h2] at hlast
    rw [h0eq] at hprev
    have hm : max 0 (z (Fin.last m)) ≤ h (Fin.last (m + 1)) - h (Fin.last m).castSucc := by
      simp only [max_def]; split_ifs <;> omega
    linarith

private lemma prefix_sum_step {L : Nat} (f : Fin L → Int) (k : Fin L) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < k.val + 1), f j) =
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < k.val), f j) + f k := by
  have hsplit : Finset.univ.filter (fun j : Fin L => j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin L => j.val < k.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnk : k ∉ Finset.univ.filter (fun j : Fin L => j.val < k.val) := by simp
  rw [hsplit, Finset.sum_insert hnk, add_comm]

private lemma sum_cycle_diff {n : Nat} (hn : 0 < n) (H : Fin n → Int) :
    ∑ i : Fin n, (H ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ - H i) = 0 := by
  let σ : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
      invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
      left_inv := fun i => by
        ext; simp only
        by_cases h : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt h]
          have : i.val + 1 + n - 1 = i.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hi : i.val + 1 = n := by omega
          rw [hi, Nat.mod_self]
          have : 0 + n - 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        ext; simp only
        by_cases h : i.val = 0
        · rw [h]
          have h1 : 0 + n - 1 < n := by omega
          rw [Nat.mod_eq_of_lt h1]
          have h2 : 0 + n - 1 + 1 = n := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (i.val + n - 1) % n = i.val - 1 := by
            have : i.val + n - 1 = (i.val - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : i.val - 1 + 1 = i.val := by omega
          rw [h2, Nat.mod_eq_of_lt i.isLt] }
  rw [Finset.sum_sub_distrib]
  have hbij : ∑ i : Fin n, H (σ i) = ∑ i : Fin n, H i :=
    Fintype.sum_equiv σ (fun i => H (σ i)) H (fun _ => rfl)
  change (∑ i : Fin n, H (σ i)) - ∑ i : Fin n, H i = 0
  rw [hbij, sub_self]

private lemma cycle_prefix_diff {n : Nat} (hn : 0 < n) (z : Fin n → Int)
    (hsum : ∑ i : Fin n, z i = 0) (i : Fin n) :
    let H := fun k : Fin n => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), z j
    H ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ - H i = z i := by
  intro H
  by_cases hlast : i.val + 1 = n
  · have hmod : (i.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
    have h0 : H ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ = 0 := by
      dsimp [H]
      have : Finset.univ.filter (fun j : Fin n => j.val < (i.val + 1) % n) = ∅ := by
        ext j; simp [hmod]
      rw [this, Finset.sum_empty]
    have huniv : Finset.univ = insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]; omega
    have hni : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
    have htot : 0 = z i + H i := by
      rw [← hsum]; conv_lhs => rw [huniv]; exact Finset.sum_insert hni
    linarith
  · have hlt : i.val + 1 < n := by omega
    have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
    have hsplit : Finset.univ.filter (fun j : Fin n => j.val < (i.val + 1) % n) =
        insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, hmod]; omega
    have hni : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
    dsimp [H]; rw [hsplit, Finset.sum_insert hni]; ring

private lemma backward_fits7 (n K : Nat) (hn : 4 ≤ n) (R : Finset (Fin n))
    (hcrit : K = 0 ∨ n < 2 * (K + 1) ∨ (Finset.univ \ R).card ≤ 3) :
    ∃ m : Fin n → Nat, ((∀ i, 0 < m i) ∧
      ∃ (N : Nat) (bound : Fin N → Fin N → Option Int)
        (src dst : (i : Fin n) → Fin (m i) → Fin N) (shift : (i : Fin n) → Fin (m i) → Int),
        ∀ z : Fin n → Int,
          ((∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (K : Int)) ↔
          ∃ H : Fin N → Int,
            (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
            ∀ i j, z i = shift i j + H (dst i j) - H (src i j)) ∧
      (∀ i, i ∉ R → m i = 1) ∧ ∀ i, m i ≤ 7 := by
  have hn_pos : 0 < n := by omega
  rcases hcrit with rfl | hsmall | hcard3
  · refine ⟨fun _ => 1, ⟨fun _ => Nat.zero_lt_one, 1, fun _ _ => some 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩,
      fun _ _ => rfl, fun _ => by dsimp; omega⟩
    intro z
    constructor
    · rintro ⟨hz1, hz0, hzp⟩
      refine ⟨fun _ => 0, fun _ _ c hc => by injection hc with h; subst h; simp, fun i _ => ?_⟩
      have hge0 : ∀ j : Fin n, 0 ≤ max 0 (z j) := fun j => le_max_left 0 _
      have hle0 : ∀ j : Fin n, max 0 (z j) ≤ 0 := fun j =>
        le_trans (Finset.single_le_sum (fun k _ => hge0 k) (Finset.mem_univ j)) (by simpa using hzp)
      have hz_le0 : ∀ j : Fin n, z j ≤ 0 := fun j => le_trans (le_max_right 0 _) (hle0 j)
      have hz_ge0 : ∀ j : Fin n, 0 ≤ z j := by
        intro j
        by_contra hlt
        have hsum_neg : ∑ k : Fin n, z k < 0 := by
          have := (Finset.add_sum_erase Finset.univ z (Finset.mem_univ j)).symm
          have hrest : ∑ k ∈ Finset.univ.erase j, z k ≤ 0 :=
            Finset.sum_nonpos (fun k _ => hz_le0 k)
          omega
        omega
      have : z i = 0 := by linarith [hz_le0 i, hz_ge0 i]
      simpa using this
    · rintro ⟨H, _, hread⟩
      have hz0 : ∀ i, z i = 0 := fun i => by simpa using hread i 0
      refine ⟨fun i => by rw [hz0 i]; decide, by simp [hz0], by simp [hz0]⟩
  · let succN : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
    let bound : Fin n → Fin n → Option Int := fun u v =>
      if v = succN u ∨ u = succN v then some 1 else none
    refine ⟨fun _ => 1, ⟨fun _ => Nat.zero_lt_one, n, bound, fun i _ => i, fun i _ => succN i, fun _ _ => 0, ?_⟩,
      fun _ _ => rfl, fun _ => by dsimp; omega⟩
    intro z
    constructor
    · rintro ⟨hz1, hz0, _⟩
      let H : Fin n → Int := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), z j
      refine ⟨H, ?_, fun i _ => ?_⟩
      · intro u v c hc
        dsimp [bound] at hc
        by_cases h : v = succN u ∨ u = succN v
        · rw [if_pos h] at hc
          injection hc with hceq; subst hceq
          rcases h with rfl | rfl
          · have hd : H (succN u) - H u = z u := cycle_prefix_diff hn_pos z hz0 u
            have hb := hz1 u; omega
          · have hd : H (succN v) - H v = z v := cycle_prefix_diff hn_pos z hz0 v
            have hb := hz1 v; omega
        · rw [if_neg h] at hc; cases hc
      · have hd : H (succN i) - H i = z i := cycle_prefix_diff hn_pos z hz0 i
        linarith
    · rintro ⟨H, hbd, hread⟩
      have hz_eq : ∀ i, z i = H (succN i) - H i := fun i => by simpa using hread i 0
      have hz1 : ∀ i, (z i).natAbs ≤ 1 := by
        intro i
        have h1 : H (succN i) - H i ≤ 1 := hbd i (succN i) 1 (by simp [bound])
        have h2 : H i - H (succN i) ≤ 1 := hbd (succN i) i 1 (by simp [bound])
        rw [hz_eq i]; omega
      have hz0 : ∑ i : Fin n, z i = 0 := by
        have : ∑ i : Fin n, z i = ∑ i : Fin n, (H (succN i) - H i) := Finset.sum_congr rfl (fun i _ => hz_eq i)
        rw [this]; exact sum_cycle_diff hn_pos H
      have hzp : ∑ i : Fin n, max 0 (z i) ≤ (K : Int) := by
        have h2 : ∑ i : Fin n, (max 0 (z i) + max 0 (-z i)) ≤ (n : Int) := by
          calc ∑ i : Fin n, (max 0 (z i) + max 0 (-z i))
              ≤ ∑ _i : Fin n, (1 : Int) := by
                apply Finset.sum_le_sum; intro i _
                have := hz1 i; simp only [max_def]; split_ifs <;> omega
            _ = (n : Int) := by simp
        have hdiff : ∑ i : Fin n, (max 0 (z i) - max 0 (-z i)) = 0 := by
          have : ∑ i : Fin n, (max 0 (z i) - max 0 (-z i)) = ∑ i : Fin n, z i := by
            apply Finset.sum_congr rfl; intro i _; simp only [max_def]; split_ifs <;> omega
          rw [this, hz0]
        rw [Finset.sum_add_distrib] at h2
        rw [Finset.sum_sub_distrib] at hdiff
        omega
      exact ⟨hz1, hz0, hzp⟩
  · let S : Finset (Fin n) := Finset.univ \ R
    have hS_le3 : S.card ≤ 3 := hcard3
    have hcomp_card : (Finset.univ \ S).card = n - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hcomp_ge : 3 - S.card ≤ (Finset.univ \ S).card := by omega
    obtain ⟨Pad, hPad_sub, hPad_card⟩ := Finset.exists_subset_card_eq hcomp_ge
    have hdisj_SP : Disjoint S Pad := by
      rw [Finset.disjoint_left]; intro x hx hx'; exact (Finset.mem_sdiff.mp (hPad_sub hx')).2 hx
    let T3 : Finset (Fin n) := S ∪ Pad
    have hT3_card : T3.card = 3 := by
      rw [Finset.card_union_of_disjoint hdisj_SP, hPad_card]; omega
    have hS_sub_T3 : S ⊆ T3 := Finset.subset_union_left
    let Rest : Finset (Fin n) := Finset.univ \ T3
    let L : Nat := n - 3
    have hL_pos : 1 ≤ L := by omega
    have hRest_card : Rest.card = L := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T3), Finset.card_univ, Fintype.card_fin, hT3_card]
    let eT3 : Fin 3 ≃ T3 := (Fintype.equivFinOfCardEq (by simpa using hT3_card)).symm
    let eRest : Fin L ≃ Rest := (Fintype.equivFinOfCardEq (by simpa using hRest_card)).symm
    let perm : Fin n ≃ Fin n :=
      { toFun := fun k =>
          if h : k.val < 3 then (eT3 ⟨k.val, h⟩).val
          else (eRest ⟨k.val - 3, by omega⟩).val
        invFun := fun i =>
          if h : i ∈ T3 then ⟨(eT3.symm ⟨i, h⟩).val, by omega⟩
          else ⟨3 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).val, by
            have := (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).isLt; omega⟩
        left_inv := fun k => by
          apply Fin.ext; dsimp only
          by_cases h : k.val < 3
          · simp only [h, ↓reduceDIte]
            have hm : (eT3 ⟨k.val, h⟩).val ∈ T3 := (eT3 ⟨k.val, h⟩).property
            simp only [hm, ↓reduceDIte]
            exact congrArg Fin.val (eT3.symm_apply_apply ⟨k.val, h⟩)
          · simp only [h, ↓reduceDIte]
            have hnr : (eRest ⟨k.val - 3, by omega⟩).val ∉ T3 :=
              (Finset.mem_sdiff.mp (eRest ⟨k.val - 3, by omega⟩).property).2
            simp only [hnr, ↓reduceDIte]
            have hval : (eRest.symm ⟨(eRest ⟨k.val - 3, by omega⟩).val,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnr⟩⟩).val = k.val - 3 :=
              congrArg Fin.val (eRest.symm_apply_apply ⟨k.val - 3, by omega⟩)
            omega
        right_inv := fun i => by
          dsimp only
          by_cases h : i ∈ T3
          · rw [dif_pos h]
            have hlt : (eT3.symm ⟨i, h⟩).val < 3 := (eT3.symm ⟨i, h⟩).isLt
            rw [dif_pos hlt]
            exact congrArg Subtype.val (eT3.apply_symm_apply ⟨i, h⟩)
          · rw [dif_neg h]
            have hge : ¬ (3 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).val < 3) := by omega
            rw [dif_neg hge]
            have hfin : (⟨3 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).val - 3, by
                have := (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).isLt; omega⟩ : Fin L) =
                eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩ := by
              apply Fin.ext; simp
            rw [hfin]
            exact congrArg Subtype.val (eRest.apply_symm_apply ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) }
    have hperm_T3 : ∀ k : Fin n, perm k ∈ T3 ↔ k.val < 3 := by
      intro k
      dsimp [perm]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => (eT3 ⟨k.val, h⟩).property⟩
      · exact ⟨fun hm => ((Finset.mem_sdiff.mp (eRest ⟨k.val - 3, by omega⟩).property).2 hm).elim, fun hlt => (h hlt).elim⟩
    let m : Fin n → Nat := fun i => if i ∈ T3 then 1 else 7
    let V := Fin n ⊕ (Fin 6 × (Fin (L + 1) ⊕ Fin L))
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let succN : Fin n → Fin n := fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩
    let startC : Fin 6 → Fin n := fun c =>
      if c = 0 then ⟨1, by omega⟩
      else if c = 1 then ⟨2, by omega⟩
      else if c = 2 then ⟨3, by omega⟩
      else if c = 3 then ⟨0, by omega⟩
      else if c = 4 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    let endC1 : Fin 6 → Fin n := fun c =>
      if c = 0 then ⟨0, by omega⟩
      else if c = 1 then ⟨1, by omega⟩
      else if c = 2 then ⟨2, by omega⟩
      else if c = 3 then ⟨1, by omega⟩
      else if c = 4 then ⟨2, by omega⟩
      else ⟨3, by omega⟩
    let boundV : V → V → Option Int := fun u v =>
      match u, v with
      | Sum.inl k1, Sum.inl k2 => if k2 = succN k1 ∨ k1 = succN k2 then some 1 else none
      | Sum.inr (c, Sum.inl j), Sum.inl k => if j = 0 ∧ k = startC c then some 0 else none
      | Sum.inl k, Sum.inr (c, Sum.inl j) =>
          if j = Fin.last L ∧ (k = endC1 c ∨ (c = 0 ∧ k = ⟨1, by omega⟩) ∨ (c = 3 ∧ k = ⟨0, by omega⟩)) then some (K : Int) else none
      | Sum.inr (c1, Sum.inl j1), Sum.inr (c2, Sum.inl j2) =>
          if c1 = c2 ∧ j1.val = j2.val + 1 then some 0 else none
      | Sum.inr (c1, Sum.inl j1), Sum.inr (c2, Sum.inr j2) =>
          if c1 = c2 ∧ j1.val = j2.val + 1 then some 0 else none
      | _, _ => none
    let bound : Fin (Fintype.card V) → Fin (Fintype.card V) → Option Int :=
      fun u v => boundV (eV.symm u) (eV.symm v)
    let srcV : (i : Fin n) → Fin (m i) → V := fun i j =>
      if h : i ∈ T3 then Sum.inl (perm.symm i)
      else
        if hj : j.val = 0 then Sum.inl (perm.symm i)
        else
          let c : Fin 6 := ⟨j.val - 1, by
            have h1 : j.val < m i := j.isLt
            have h2 : m i = 7 := by dsimp [m]; rw [if_neg h]
            omega⟩
          let idx : Fin L := ⟨(perm.symm i).val - 3, by
            have hge : ¬ (perm.symm i).val < 3 := by
              intro hlt; have hm := (hperm_T3 (perm.symm i)).mpr hlt; rw [perm.apply_symm_apply] at hm; exact h hm
            have := (perm.symm i).isLt; omega⟩
          if c.val < 3 then Sum.inr (c, Sum.inl idx.castSucc)
          else Sum.inr (c, Sum.inr idx)
    let dstV : (i : Fin n) → Fin (m i) → V := fun i j =>
      if h : i ∈ T3 then Sum.inl (succN (perm.symm i))
      else
        if hj : j.val = 0 then Sum.inl (succN (perm.symm i))
        else
          let c : Fin 6 := ⟨j.val - 1, by
            have h1 : j.val < m i := j.isLt
            have h2 : m i = 7 := by dsimp [m]; rw [if_neg h]
            omega⟩
          let idx : Fin L := ⟨(perm.symm i).val - 3, by
            have hge : ¬ (perm.symm i).val < 3 := by
              intro hlt; have hm := (hperm_T3 (perm.symm i)).mpr hlt; rw [perm.apply_symm_apply] at hm; exact h hm
            have := (perm.symm i).isLt; omega⟩
          if c.val < 3 then Sum.inr (c, Sum.inr idx)
          else Sum.inr (c, Sum.inl idx.castSucc)
    let src : (i : Fin n) → Fin (m i) → Fin (Fintype.card V) := fun i j => eV (srcV i j)
    let dst : (i : Fin n) → Fin (m i) → Fin (Fintype.card V) := fun i j => eV (dstV i j)
    refine ⟨m, ⟨fun i => by dsimp [m]; split_ifs <;> omega, Fintype.card V, bound, src, dst, fun _ _ => 0, ?_⟩,
      fun i hi => by
        have hS : i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        dsimp [m]; rw [if_pos (hS_sub_T3 hS)],
      fun i => by dsimp [m]; split_ifs <;> omega⟩
    intro z
    let zP : Fin n → Int := fun k => z (perm k)
    let zRest : Fin L → Int := fun idx => zP ⟨3 + idx.val, by omega⟩
    have hzP_sum : ∑ k : Fin n, zP k = ∑ i : Fin n, z i :=
      Fintype.sum_equiv perm zP z (fun _ => rfl)
    have hzP_pos : ∑ k : Fin n, max 0 (zP k) = ∑ i : Fin n, max 0 (z i) :=
      Fintype.sum_equiv perm (fun k => max 0 (zP k)) (fun i => max 0 (z i)) (fun _ => rfl)
    have hsplit3 : ∀ f : Fin n → Int,
        ∑ k : Fin n, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
          ∑ idx : Fin L, f ⟨3 + idx.val, by omega⟩ := by
      intro f
      let A3 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < 3)
      let B3 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => 3 ≤ k.val)
      have hdisj : Disjoint A3 B3 := by
        rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
      have hunion : Finset.univ = A3 ∪ B3 := by
        ext k; simp only [A3, B3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
      have hA3_eq : A3 = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext k; simp only [A3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      have hsumA3 : ∑ k ∈ A3, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
        rw [hA3_eq, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
        ring
      have hsumB3 : ∑ k ∈ B3, f k = ∑ idx : Fin L, f ⟨3 + idx.val, by omega⟩ := by
        refine Finset.sum_bij (fun k hk => ⟨k.val - 3, by have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k1 hk1 k2 hk2 h
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          have hv : k1.val - 3 = k2.val - 3 := congrArg Fin.val h
          ext; omega
        · intro idx _
          refine ⟨⟨3 + idx.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
          ext; simp
        · intro k hk
          have h1 := (Finset.mem_filter.mp hk).2
          congr 1; ext; simp; omega
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj, hsumA3, hsumB3]
    constructor
    · rintro ⟨hz1, hz0, hzp⟩
      have hzP0 : ∑ k : Fin n, zP k = 0 := by rw [hzP_sum, hz0]
      let HC : Fin n → Int := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), zP j
      have hHC_step : ∀ k : Fin n, HC (succN k) - HC k = zP k := fun k => cycle_prefix_diff hn_pos zP hzP0 k
      let P := ∑ idx : Fin L, max 0 (zRest idx)
      let M := ∑ idx : Fin L, max 0 (-zRest idx)
      have hbal : P - M = -(zP ⟨0, by omega⟩ + zP ⟨1, by omega⟩ + zP ⟨2, by omega⟩) := by
        have h1 : P - M = ∑ idx : Fin L, zRest idx := by
          dsimp [P, M]; rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro idx _; simp only [max_def]; split_ifs <;> omega
        have h2 := hsplit3 zP; rw [hzP0] at h2
        dsimp [zRest] at h1; linarith
      have hpos_tot : P + max 0 (zP ⟨0, by omega⟩) + max 0 (zP ⟨1, by omega⟩) + max 0 (zP ⟨2, by omega⟩) ≤ (K : Int) := by
        have h2 := hsplit3 (fun k => max 0 (zP k))
        rw [hzP_pos] at h2
        dsimp [P, zRest]; linarith
      have h8 := (six_chain_budget (zP ⟨0, by omega⟩) (zP ⟨1, by omega⟩) (zP ⟨2, by omega⟩) P M (K : Int)
        (hz1 _) (hz1 _) (hz1 _) hbal).mp hpos_tot
      let HV : V → Int := fun v =>
        match v with
        | Sum.inl k => HC k
        | Sum.inr (c, Sum.inl j) =>
            HC (startC c) + ∑ idx ∈ Finset.univ.filter (fun idx : Fin L => idx.val < j.val),
              if c.val < 3 then max 0 (zRest idx) else max 0 (-zRest idx)
        | Sum.inr (c, Sum.inr idx) =>
            (HC (startC c) + ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < idx.val),
              if c.val < 3 then max 0 (zRest j) else max 0 (-zRest j)) +
            (if c.val < 3 then zRest idx else -zRest idx)
      refine ⟨fun w => HV (eV.symm w), ?_, ?_⟩
      · intro u v w hbd
        dsimp only at hbd ⊢
        dsimp [bound] at hbd
        generalize eV.symm u = uV at hbd ⊢
        generalize eV.symm v = vV at hbd ⊢
        rcases uV with k1 | ⟨c1, j1 | idx1⟩ <;> rcases vV with k2 | ⟨c2, j2 | idx2⟩
        · dsimp [boundV] at hbd
          by_cases h : k2 = succN k1 ∨ k1 = succN k2
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            rcases h with rfl | rfl
            · have hd := hHC_step k1; have hb := hz1 (perm k1); dsimp [HV, zP] at hd ⊢; omega
            · have hd := hHC_step k2; have hb := hz1 (perm k2); dsimp [HV, zP] at hd ⊢; omega
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd
          by_cases h : j2 = Fin.last L ∧ (k1 = endC1 c2 ∨ (c2 = 0 ∧ k1 = ⟨1, by omega⟩) ∨ (c2 = 3 ∧ k1 = ⟨0, by omega⟩))
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            obtain ⟨hjL, hk⟩ := h
            have hfull : (∑ idx ∈ Finset.univ.filter (fun idx : Fin L => idx.val < j2.val),
                if c2.val < 3 then max 0 (zRest idx) else max 0 (-zRest idx)) =
                if c2.val < 3 then P else M := by
              have hfilt : Finset.univ.filter (fun idx : Fin L => idx.val < j2.val) = Finset.univ := by
                ext idx; simp [hjL, Fin.last]
              rw [hfilt]
              by_cases hc3 : c2.val < 3
              · rw [if_pos hc3]; simp [P, hc3]
              · rw [if_neg hc3]; simp [M, hc3]
            dsimp [HV]; rw [hfull]
            have hs0 : succN ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
            have hs1 : succN ⟨1, by omega⟩ = ⟨2, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
            have hs2 : succN ⟨2, by omega⟩ = ⟨3, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
            have h01 : HC ⟨1, by omega⟩ - HC ⟨0, by omega⟩ = zP ⟨0, by omega⟩ := by rw [← hs0]; exact hHC_step ⟨0, by omega⟩
            have h12 : HC ⟨2, by omega⟩ - HC ⟨1, by omega⟩ = zP ⟨1, by omega⟩ := by rw [← hs1]; exact hHC_step ⟨1, by omega⟩
            have h23 : HC ⟨3, by omega⟩ - HC ⟨2, by omega⟩ = zP ⟨2, by omega⟩ := by rw [← hs2]; exact hHC_step ⟨2, by omega⟩
            have hc_cases : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 ∨ c2 = 4 ∨ c2 = 5 := by
              fin_cases c2 <;> simp
            rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl
            · have hlt : (0 : Fin 6).val < 3 := by decide
              have hsc : startC 0 = ⟨1, by omega⟩ := rfl
              have hec : endC1 0 = ⟨0, by omega⟩ := rfl
              rw [if_pos hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨_, rfl⟩ | ⟨h3, _⟩
              · linarith [h8.2.1, h01]
              · linarith [h8.1]
              · exact (by decide : ¬ ((0 : Fin 6) = 3)) h3 |>.elim
            · have hlt : (1 : Fin 6).val < 3 := by decide
              have hsc : startC 1 = ⟨2, by omega⟩ := rfl
              have hec : endC1 1 = ⟨1, by omega⟩ := rfl
              rw [if_pos hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨h3, _⟩
              · linarith [h8.2.2.1, h12]
              · exact (by decide : ¬ ((1 : Fin 6) = 0)) h0 |>.elim
              · exact (by decide : ¬ ((1 : Fin 6) = 3)) h3 |>.elim
            · have hlt : (2 : Fin 6).val < 3 := by decide
              have hsc : startC 2 = ⟨3, by omega⟩ := rfl
              have hec : endC1 2 = ⟨2, by omega⟩ := rfl
              rw [if_pos hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨h3, _⟩
              · linarith [h8.2.2.2.1, h23]
              · exact (by decide : ¬ ((2 : Fin 6) = 0)) h0 |>.elim
              · exact (by decide : ¬ ((2 : Fin 6) = 3)) h3 |>.elim
            · have hlt : ¬ ((3 : Fin 6).val < 3) := by decide
              have hsc : startC 3 = ⟨0, by omega⟩ := rfl
              have hec : endC1 3 = ⟨1, by omega⟩ := rfl
              rw [if_neg hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨_, rfl⟩
              · linarith [h8.2.2.2.2.2.1, h01]
              · exact (by decide : ¬ ((3 : Fin 6) = 0)) h0 |>.elim
              · linarith [h8.2.2.2.2.1]
            · have hlt : ¬ ((4 : Fin 6).val < 3) := by decide
              have hsc : startC 4 = ⟨1, by omega⟩ := rfl
              have hec : endC1 4 = ⟨2, by omega⟩ := rfl
              rw [if_neg hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨h3, _⟩
              · linarith [h8.2.2.2.2.2.2.1, h12]
              · exact (by decide : ¬ ((4 : Fin 6) = 0)) h0 |>.elim
              · exact (by decide : ¬ ((4 : Fin 6) = 3)) h3 |>.elim
            · have hlt : ¬ ((5 : Fin 6).val < 3) := by decide
              have hsc : startC 5 = ⟨2, by omega⟩ := rfl
              have hec : endC1 5 = ⟨3, by omega⟩ := rfl
              rw [if_neg hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨h3, _⟩
              · linarith [h8.2.2.2.2.2.2.2, h23]
              · exact (by decide : ¬ ((5 : Fin 6) = 0)) h0 |>.elim
              · exact (by decide : ¬ ((5 : Fin 6) = 3)) h3 |>.elim
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd; cases hbd
        · dsimp [boundV] at hbd
          by_cases h : j1 = 0 ∧ k2 = startC c1
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            obtain ⟨hj0, rfl⟩ := h
            dsimp [HV]; subst hj0
            have hemp : Finset.univ.filter (fun idx : Fin L => idx.val < (0 : Fin (L + 1)).val) = ∅ := by ext idx; simp
            rw [hemp]; simp
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd
          by_cases h : c1 = c2 ∧ j1.val = j2.val + 1
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            obtain ⟨rfl, hj12⟩ := h
            dsimp [HV]
            let idx : Fin L := ⟨j2.val, by omega⟩
            have hstep := prefix_sum_step (fun j : Fin L => if c1.val < 3 then max 0 (zRest j) else max 0 (-zRest j)) idx
            have hsub : (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < j1.val),
                if c1.val < 3 then max 0 (zRest x) else max 0 (-zRest x)) =
                (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < j2.val),
                  if c1.val < 3 then max 0 (zRest x) else max 0 (-zRest x)) +
                (if c1.val < 3 then max 0 (zRest idx) else max 0 (-zRest idx)) := by
              rw [hj12]; exact hstep
            have hnn : 0 ≤ (if c1.val < 3 then max 0 (zRest idx) else max 0 (-zRest idx)) := by
              split_ifs <;> exact le_max_left 0 _
            linarith
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd
          by_cases h : c1 = c2 ∧ j1.val = idx2.val + 1
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            obtain ⟨rfl, hj12⟩ := h
            dsimp [HV]
            have hstep := prefix_sum_step (fun j : Fin L => if c1.val < 3 then max 0 (zRest j) else max 0 (-zRest j)) idx2
            have hsub : (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < j1.val),
                if c1.val < 3 then max 0 (zRest x) else max 0 (-zRest x)) =
                (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < idx2.val),
                  if c1.val < 3 then max 0 (zRest x) else max 0 (-zRest x)) +
                (if c1.val < 3 then max 0 (zRest idx2) else max 0 (-zRest idx2)) := by
              rw [hj12]; exact hstep
            have hle : (if c1.val < 3 then zRest idx2 else -zRest idx2) ≤
                (if c1.val < 3 then max 0 (zRest idx2) else max 0 (-zRest idx2)) := by
              split_ifs <;> exact le_max_right 0 _
            linarith
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd; cases hbd
        · dsimp [boundV] at hbd; cases hbd
        · dsimp [boundV] at hbd; cases hbd
      · intro i j
        dsimp [src, dst]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, zero_add]
        by_cases hi : i ∈ T3
        · dsimp [srcV, dstV]; rw [dif_pos hi, dif_pos hi]
          dsimp [HV]; rw [hHC_step (perm.symm i)]; dsimp [zP]; rw [perm.apply_symm_apply]
        · dsimp [srcV, dstV]; rw [dif_neg hi, dif_neg hi]
          by_cases hj : j.val = 0
          · rw [dif_pos hj, dif_pos hj]
            dsimp [HV]; rw [hHC_step (perm.symm i)]; dsimp [zP]; rw [perm.apply_symm_apply]
          · rw [dif_neg hj, dif_neg hj]
            have hge3 : 3 ≤ (perm.symm i).val := by
              by_contra hlt; push_neg at hlt
              have hm := (hperm_T3 (perm.symm i)).mpr hlt
              rw [perm.apply_symm_apply] at hm; exact hi hm
            let idx : Fin L := ⟨(perm.symm i).val - 3, by have := (perm.symm i).isLt; omega⟩
            have hzR : zRest idx = z i := by
              dsimp [zRest, zP, idx]
              have heq : (⟨3 + ((perm.symm i).val - 3), by omega⟩ : Fin n) = perm.symm i := by ext; simp; omega
              rw [heq, perm.apply_symm_apply]
            split_ifs with hc3 <;> dsimp [HV] <;> simp only [Fin.val_castSucc, hc3, ↓reduceIte] <;> linarith [hzR]
    · rintro ⟨H, hbd, hread⟩
      let HV : V → Int := fun v => H (eV v)
      have hbdV : ∀ u v w, boundV u v = some w → HV v - HV u ≤ w := fun u v w h => by
        have := hbd (eV u) (eV v) w (by dsimp [bound]; simpa using h)
        exact this
      have hcycle_eq : ∀ k : Fin n, zP k = HV (Sum.inl (succN k)) - HV (Sum.inl k) := by
        intro k
        let i := perm k
        have h0 : 0 < m i := by dsimp [m]; split_ifs <;> omega
        have hr := hread i ⟨0, h0⟩
        dsimp [src, dst, srcV, dstV] at hr
        simp only [ite_self] at hr
        simpa [HV, zP, i, perm.symm_apply_apply] using hr
      have hzP1 : ∀ k : Fin n, (zP k).natAbs ≤ 1 := by
        intro k
        have h1 : HV (Sum.inl (succN k)) - HV (Sum.inl k) ≤ 1 := hbdV _ _ 1 (by simp [boundV])
        have h2 : HV (Sum.inl k) - HV (Sum.inl (succN k)) ≤ 1 := hbdV _ _ 1 (by simp [boundV])
        rw [hcycle_eq k]; omega
      have hz1 : ∀ i, (z i).natAbs ≤ 1 := fun i => by simpa [zP] using hzP1 (perm.symm i)
      have hzP0 : ∑ k : Fin n, zP k = 0 := by
        have : ∑ k : Fin n, zP k = ∑ k : Fin n, (HV (Sum.inl (succN k)) - HV (Sum.inl k)) :=
          Finset.sum_congr rfl (fun k _ => hcycle_eq k)
        rw [this]; exact sum_cycle_diff hn_pos (fun k => HV (Sum.inl k))
      have hz0 : ∑ i : Fin n, z i = 0 := by rw [← hzP_sum, hzP0]
      have hchain_read : ∀ (c : Fin 6) (idx : Fin L),
          (if c.val < 3 then zRest idx else -zRest idx) =
          HV (Sum.inr (c, Sum.inr idx)) - HV (Sum.inr (c, Sum.inl idx.castSucc)) := by
        intro c idx
        let k : Fin n := ⟨3 + idx.val, by omega⟩
        let i := perm k
        have hni : i ∉ T3 := by
          intro hm; have hlt := (hperm_T3 k).mp hm; dsimp [k] at hlt; omega
        have hm7 : m i = 7 := by dsimp [m]; rw [if_neg hni]
        let j : Fin (m i) := ⟨c.val + 1, by rw [hm7]; omega⟩
        have hr := hread i j
        dsimp [src, dst, srcV, dstV] at hr
        rw [dif_neg hni, dif_neg hni, dif_neg (by dsimp [j]; omega), dif_neg (by dsimp [j]; omega)] at hr
        have hc_eq : (⟨j.val - 1, by have h1 : j.val < m i := j.isLt; omega⟩ : Fin 6) = c := by
          apply Fin.ext; dsimp [j]
        have hjm : j.val - 1 = c.val := by dsimp [j]
        have hps : (perm.symm i).val = 3 + idx.val := by
          dsimp [i]; rw [perm.symm_apply_apply]
        have hidx_eq : (⟨(perm.symm i).val - 3, by have := (perm.symm i).isLt; omega⟩ : Fin L) = idx := by
          apply Fin.ext; dsimp only; omega
        have hcs_eq : (⟨(perm.symm i).val - 3, by have := (perm.symm i).isLt; omega⟩ : Fin (L + 1)) = idx.castSucc := by
          apply Fin.ext; dsimp [Fin.castSucc]; omega
        simp only [hc_eq, hjm, Fin.eta, hidx_eq, hcs_eq, zero_add] at hr
        have hzi : z i = zRest idx := rfl
        rw [hzi] at hr
        by_cases hc3 : c.val < 3
        · simp only [hc3, ↓reduceIte] at hr ⊢; exact hr
        · simp only [hc3, ↓reduceIte] at hr ⊢; linarith
      have hchain_lb : ∀ c : Fin 6,
          (∑ idx : Fin L, max 0 (if c.val < 3 then zRest idx else -zRest idx)) ≤
          HV (Sum.inr (c, Sum.inl (Fin.last L))) - HV (Sum.inl (startC c)) := by
        intro c
        have hmono := chain_mono_bound (fun idx : Fin L => if c.val < 3 then zRest idx else -zRest idx)
          (fun j : Fin (L + 1) => HV (Sum.inr (c, Sum.inl j))) (fun idx => by
            have h1 : HV (Sum.inr (c, Sum.inl idx.castSucc)) - HV (Sum.inr (c, Sum.inl idx.succ)) ≤ 0 :=
              hbdV _ _ 0 (by dsimp [boundV]; rw [if_pos ⟨rfl, rfl⟩])
            have h2 : HV (Sum.inr (c, Sum.inr idx)) - HV (Sum.inr (c, Sum.inl idx.succ)) ≤ 0 :=
              hbdV _ _ 0 (by dsimp [boundV]; rw [if_pos ⟨rfl, rfl⟩])
            have h3 := hchain_read c idx
            exact ⟨by linarith, by linarith⟩)
        have hstart : HV (Sum.inl (startC c)) - HV (Sum.inr (c, Sum.inl 0)) ≤ 0 :=
          hbdV _ _ 0 (by dsimp [boundV]; rw [if_pos ⟨rfl, rfl⟩])
        linarith
      let P := ∑ idx : Fin L, max 0 (zRest idx)
      let M := ∑ idx : Fin L, max 0 (-zRest idx)
      have hs0 : succN ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
      have hs1 : succN ⟨1, by omega⟩ = ⟨2, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
      have hs2 : succN ⟨2, by omega⟩ = ⟨3, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
      have h01 : HV (Sum.inl ⟨1, by omega⟩) - HV (Sum.inl ⟨0, by omega⟩) = zP ⟨0, by omega⟩ := by
        rw [← hs0]; exact (hcycle_eq ⟨0, by omega⟩).symm
      have h12 : HV (Sum.inl ⟨2, by omega⟩) - HV (Sum.inl ⟨1, by omega⟩) = zP ⟨1, by omega⟩ := by
        rw [← hs1]; exact (hcycle_eq ⟨1, by omega⟩).symm
      have h23 : HV (Sum.inl ⟨3, by omega⟩) - HV (Sum.inl ⟨2, by omega⟩) = zP ⟨2, by omega⟩ := by
        rw [← hs2]; exact (hcycle_eq ⟨2, by omega⟩).symm
      have hsc0 : startC 0 = ⟨1, by omega⟩ := by simp [startC]
      have hsc1 : startC 1 = ⟨2, by omega⟩ := by simp [startC]
      have hsc2 : startC 2 = ⟨3, by omega⟩ := by simp [startC]
      have hsc3 : startC 3 = ⟨0, by omega⟩ := by simp [startC]
      have hsc4 : startC 4 = ⟨1, by omega⟩ := by simp [startC]
      have hsc5 : startC 5 = ⟨2, by omega⟩ := by simp [startC]
      have hP_le : P ≤ (K : Int) := by
        have h1 := hchain_lb 0; rw [hsc0] at h1
        have h2 : HV (Sum.inr (0, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨1, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV]; rw [if_pos ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩])
        dsimp [P] at h1 ⊢; linarith
      have hPx0 : P + zP ⟨0, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 0; rw [hsc0] at h1
        have h2 : HV (Sum.inr (0, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨0, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        dsimp [P] at h1 ⊢; linarith
      have hPx1 : P + zP ⟨1, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 1; rw [hsc1] at h1
        have h2 : HV (Sum.inr (1, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨1, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        dsimp [P] at h1 ⊢; linarith
      have hPx2 : P + zP ⟨2, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 2; rw [hsc2] at h1
        have h2 : HV (Sum.inr (2, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨2, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        dsimp [P] at h1 ⊢; linarith
      have hM_le : M ≤ (K : Int) := by
        have h1 := hchain_lb 3; rw [hsc3] at h1
        have h2 : HV (Sum.inr (3, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨0, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV]; rw [if_pos ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩])
        have h3lt : ¬ ((3 : Fin 6).val < 3) := by decide
        simp only [h3lt, ↓reduceIte] at h1; dsimp [M]; linarith
      have hMx0 : M - zP ⟨0, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 3; rw [hsc3] at h1
        have h2 : HV (Sum.inr (3, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨1, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        have h3lt : ¬ ((3 : Fin 6).val < 3) := by decide
        simp only [h3lt, ↓reduceIte] at h1; dsimp [M]; linarith
      have hMx1 : M - zP ⟨1, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 4; rw [hsc4] at h1
        have h2 : HV (Sum.inr (4, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨2, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        have h4lt : ¬ ((4 : Fin 6).val < 3) := by decide
        simp only [h4lt, ↓reduceIte] at h1; dsimp [M]; linarith
      have hMx2 : M - zP ⟨2, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 5; rw [hsc5] at h1
        have h2 : HV (Sum.inr (5, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨3, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        have h5lt : ¬ ((5 : Fin 6).val < 3) := by decide
        simp only [h5lt, ↓reduceIte] at h1; dsimp [M]; linarith
      have hbal : P - M = -(zP ⟨0, by omega⟩ + zP ⟨1, by omega⟩ + zP ⟨2, by omega⟩) := by
        have h1 : P - M = ∑ idx : Fin L, zRest idx := by
          dsimp [P, M]; rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro idx _; simp only [max_def]; split_ifs <;> omega
        have h2 := hsplit3 zP; rw [hzP0] at h2
        dsimp [zRest] at h1; linarith
      have hpos_tot := (six_chain_budget (zP ⟨0, by omega⟩) (zP ⟨1, by omega⟩) (zP ⟨2, by omega⟩) P M (K : Int)
        (hzP1 _) (hzP1 _) (hzP1 _) hbal).mpr ⟨hP_le, hPx0, hPx1, hPx2, hM_le, hMx0, hMx1, hMx2⟩
      have hzp : ∑ i : Fin n, max 0 (z i) ≤ (K : Int) := by
        rw [← hzP_pos, hsplit3 (fun k => max 0 (zP k))]
        dsimp [P, zRest] at hpos_tot; linarith
      exact ⟨hz1, hz0, hzp⟩

end PEqualNP.Outside.L_lib_2337

theorem PEqualNP.Outside.L_lib_2337 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n K : Nat, 4 ≤ n →
  let I := Fin n
  let ok := fun z : I → Int =>
    (∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (K : Int)
  let enc := fun m : I → Nat => (∀ i, 0 < m i) ∧
    ∃ (N : Nat) (bound : Fin N → Fin N → Option Int)
      (src dst : (i : I) → Fin (m i) → Fin N) (shift : (i : I) → Fin (m i) → Int),
      ∀ z, ok z ↔ ∃ H : Fin N → Int,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)
  ∀ R : Finset I,
    let fits := fun (cap : Nat) => ∃ m, enc m ∧
      (∀ i, i ∉ R → m i = 1) ∧ ∀ i, m i ≤ cap
    let criterion := K = 0 ∨ n < 2*(K+1) ∨ (Finset.univ \ R).card ≤ 3
    ((∃ cap, fits cap) ↔ criterion) ∧ (criterion → fits 7)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n K hn I ok enc R fits criterion
  have hback : criterion → fits 7 := by
    intro hc
    obtain ⟨m, ⟨hm_pos, N, bound, src, dst, shift, henc⟩, hm1, hm7⟩ :=
      PEqualNP.Outside.L_lib_2337.backward_fits7 n K hn R (by convert hc)
    exact ⟨m, ⟨hm_pos, N, bound, src, dst, shift, fun z => by convert henc z⟩, hm1, hm7⟩
  refine ⟨⟨?_, fun hc => ⟨7, hback hc⟩⟩, hback⟩
  rintro ⟨cap, m, ⟨hm_pos, N, bound, src, dst, shift, henc⟩, hm1, _⟩
  convert PEqualNP.Outside.L_lib_2337.forward_criterion n K hn R m N bound src dst shift hm_pos hm1 (fun z => by convert henc z)
