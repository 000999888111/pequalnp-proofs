import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2722
open Finset
open scoped Classical

section Proof
variable {k c : ℕ} {x w : Fin k → ℕ} {β : Fin k → ℚ} {R : Fin k → Fin k → Prop}

lemma price_sub_target
    (hsum : (∑ i : Fin k, ((x i : ℚ) + β i * (w i : ℚ))) = (c : ℚ))
    {l : ℕ} (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ)
    (t : ℚ) (X : Finset (Fin k)) :
    let h := fun i => (x i : ℚ) + β i * (w i : ℚ)
    (((X.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) +
      t * ((X.sum w : ℕ) : ℚ)) -
      ((c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i)) =
    ((((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) -
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), h i) +
    (∑ i ∈ X, (w i : ℚ) * max 0 (t - β i)) +
    (∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * max 0 (β i - t)) := by
  intro h
  have hx : ((X.sum x : ℕ) : ℚ) = ∑ i ∈ X, (x i : ℚ) := by push_cast; rfl
  have hw : t * ((X.sum w : ℕ) : ℚ) = ∑ i ∈ X, (w i : ℚ) * t := by
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hsplit_h : (c : ℚ) = (∑ i ∈ X, h i) + ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), h i := by
    rw [← hsum]
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i ∈ X) h).symm
    have h2 : Finset.univ.filter (fun i : Fin k => i ∈ X) = X := by ext i; simp
    rw [h2] at h1
    exact h1
  have hsplit_m : (∑ i : Fin k, (w i : ℚ) * min 0 (t - β i)) =
      (∑ i ∈ X, (w i : ℚ) * min 0 (t - β i)) +
      (∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * min 0 (t - β i)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i ∈ X)
      (fun i => (w i : ℚ) * min 0 (t - β i))).symm
    have h2 : Finset.univ.filter (fun i : Fin k => i ∈ X) = X := by ext i; simp
    rw [h2] at h1
    exact h1
  have hXeq : (∑ i ∈ X, (x i : ℚ)) + (∑ i ∈ X, (w i : ℚ) * t) - (∑ i ∈ X, h i) -
      (∑ i ∈ X, (w i : ℚ) * min 0 (t - β i)) =
      ∑ i ∈ X, (w i : ℚ) * max 0 (t - β i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [h]
    rcases le_total 0 (t - β i) with h0 | h0
    · rw [min_eq_left h0, max_eq_right h0]; ring
    · rw [min_eq_right h0, max_eq_left h0]; ring
  have hXceq : -(∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * min 0 (t - β i)) =
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * max 0 (β i - t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (t - β i) with h0 | h0
    · rw [min_eq_left h0, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h0, max_eq_right (by linarith)]; ring
  rw [hx, hw, hsplit_h, hsplit_m]
  linarith

lemma penalty_nonneg (hw : ∀ i : Fin k, 0 < w i) (t : ℚ) (X : Finset (Fin k)) :
    0 ≤ (∑ i ∈ X, (w i : ℚ) * max 0 (t - β i)) +
        (∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * max 0 (β i - t)) := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

lemma penalty_eq_zero_iff (hw : ∀ i : Fin k, 0 < w i) (t : ℚ) (X : Finset (Fin k)) :
    ((∑ i ∈ X, (w i : ℚ) * max 0 (t - β i)) +
      (∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * max 0 (β i - t)) = 0) ↔
    ((∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X)) := by
  have h1 : 0 ≤ ∑ i ∈ X, (w i : ℚ) * max 0 (t - β i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * max 0 (β i - t) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  constructor
  · intro heq
    have hs1 : ∑ i ∈ X, (w i : ℚ) * max 0 (t - β i) = 0 := by linarith
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * max 0 (β i - t) = 0 := by linarith
    have ht1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg (w i)) (le_max_left 0 (t - β i))).mp hs1
    have ht2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg (w i)) (le_max_left 0 (β i - t))).mp hs2
    constructor
    · intro i hi
      by_contra hni
      have hterm := ht2 i (by simp [hni])
      have hwi : (0 : ℚ) < (w i : ℚ) := Nat.cast_pos.mpr (hw i)
      have hmax : (0 : ℚ) < max 0 (β i - t) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact ne_of_gt (mul_pos hwi hmax) hterm
    · intro i hi hiX
      have hterm := ht1 i hiX
      have hwi : (0 : ℚ) < (w i : ℚ) := Nat.cast_pos.mpr (hw i)
      have hmax : (0 : ℚ) < max 0 (t - β i) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact ne_of_gt (mul_pos hwi hmax) hterm
  · rintro ⟨hgt, hlt⟩
    have hs1 : ∑ i ∈ X, (w i : ℚ) * max 0 (t - β i) = 0 :=
      Finset.sum_eq_zero fun i hiX => by
        have hle : t ≤ β i := by
          by_contra hc; exact hlt i (lt_of_not_ge hc) hiX
        rw [max_eq_left (by linarith), mul_zero]
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * max 0 (β i - t) = 0 :=
      Finset.sum_eq_zero fun i hiX => by
        have hni : i ∉ X := (Finset.mem_filter.mp hiX).2
        have hle : β i ≤ t := by
          by_contra hc; exact hni (hgt i (lt_of_not_ge hc))
        rw [max_eq_left (by linarith), mul_zero]
    rw [hs1, hs2, add_zero]

lemma main_proof (k c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop)
    (hw : ∀ i, 0 < w i) (hR_refl : ∀ i, R i i) (hR_trans : ∀ i j z, R i j → R j z → R i z)
    (hR_β : ∀ i j, R i j → β i = β j)
    (hh0 : ∀ i, 0 ≤ (x i : ℚ) + β i * (w i : ℚ))
    (hhz : ∀ i, (x i : ℚ) + β i * (w i : ℚ) = 0 → ∀ j, R i j → i = j)
    (hint : ∀ i, ∃ n : ℕ, (n : ℚ) = ((Finset.univ.filter (fun j => R i j ∧ R j i)).sum (fun j => (x j : ℚ) + β j * (w j : ℚ))))
    (hsum : (∑ i, ((x i : ℚ) + β i * (w i : ℚ))) = (c : ℚ))
    (l edgeBudget : ℕ) :
      let h := fun i => (x i : ℚ) + β i * (w i : ℚ)
    let agrees := fun (l : ℕ) (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ) =>
      let price := fun (t : ℚ) (X : Finset (Fin k)) =>
        ((X.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) +
          t * ((X.sum w : ℕ) : ℚ)
      let menu := fun (t : ℚ) (X : Finset (Fin k)) => (∀ i, t < β i → i ∈ X) ∧
        (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)
      ∀ t X, ((∀ Y, price t X ≤ price t Y) ↔ menu t X) ∧
        (menu t X → price t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t-β i))
    let cls := fun i => Finset.univ.filter (fun j => R i j ∧ R j i)
    let classes := Finset.univ.image cls
    let pos := Finset.univ.filter (fun i => 0 < h i)
    let ltC := fun (C D : Finset (Fin k)) => ∃ i ∈ C, ∃ j ∈ D, R i j ∧ ¬ R j i
    let links := (classes ×ˢ classes).filter
      (fun e => ltC e.1 e.2 ∧ ¬ ∃ M ∈ classes, ltC e.1 M ∧ ltC M e.2)
    (∃ (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ),
      (∑ a, (N a).card) ≤ edgeBudget ∧ agrees l N u) ↔
      (pos.image cls).card ≤ l ∧ pos.card + links.card ≤ edgeBudget := by
  let h := fun i => (x i : ℚ) + β i * (w i : ℚ)
  let cls := fun i : Fin k => Finset.univ.filter (fun j => R i j ∧ R j i)
  let classes := Finset.univ.image cls
  let pos := Finset.univ.filter (fun i => 0 < h i)
  let ltC := fun (C D : Finset (Fin k)) => ∃ i ∈ C, ∃ j ∈ D, R i j ∧ ¬ R j i
  let links := (classes ×ˢ classes).filter
    (fun e => ltC e.1 e.2 ∧ ¬ ∃ M ∈ classes, ltC e.1 M ∧ ltC M e.2)
  have hmem_cls : ∀ i j : Fin k, j ∈ cls i ↔ R i j ∧ R j i := by
    intro i j; simp [cls]
  have hcls_self : ∀ i : Fin k, i ∈ cls i := fun i => (hmem_cls i i).mpr ⟨hR_refl i, hR_refl i⟩
  have hcls_eq : ∀ i j : Fin k, R i j → R j i → cls i = cls j := by
    intro i j hij hji
    ext z; simp only [hmem_cls]
    exact ⟨fun ⟨hiz, hzi⟩ => ⟨hR_trans j i z hji hiz, hR_trans z i j hzi hij⟩,
           fun ⟨hjz, hzj⟩ => ⟨hR_trans i j z hij hjz, hR_trans z j i hzj hji⟩⟩
  have hcls_of_mem : ∀ C ∈ classes, ∀ i ∈ C, cls i = C := by
    intro C hC i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hji, hij⟩ := (hmem_cls j i).mp hi
    exact hcls_eq i j hij hji
  have hcls_disj : ∀ C ∈ classes, ∀ D ∈ classes, C ≠ D → Disjoint C D := by
    intro C hC D hD hne
    rw [Finset.disjoint_left]
    intro i hiC hiD
    exact hne ((hcls_of_mem C hC i hiC).symm.trans (hcls_of_mem D hD i hiD))
  have hltC_iff : ∀ i j : Fin k, ltC (cls i) (cls j) ↔ R i j ∧ ¬ R j i := by
    intro i j
    constructor
    · rintro ⟨a, ha, b, hb, hab, hba⟩
      obtain ⟨hia, hai⟩ := (hmem_cls i a).mp ha
      obtain ⟨hjb, hbj⟩ := (hmem_cls j b).mp hb
      exact ⟨hR_trans i a j hia (hR_trans a b j hab hbj),
        fun hji => hba (hR_trans b j a hbj (hR_trans j i a hji hia))⟩
    · intro hij
      exact ⟨i, hcls_self i, j, hcls_self j, hij⟩
  have hltC_irrefl : ∀ C ∈ classes, ¬ ltC C C := by
    intro C hC hlt
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact ((hltC_iff i i).mp hlt).2 (hR_refl i)
  have hltC_trans : ∀ C ∈ classes, ∀ D ∈ classes, ∀ E ∈ classes,
      ltC C D → ltC D E → ltC C E := by
    intro C hC D hD E hE hCD hDE
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hij, hji⟩ := (hltC_iff i j).mp hCD
    obtain ⟨hjz, hzj⟩ := (hltC_iff j z).mp hDE
    rw [hltC_iff]
    exact ⟨hR_trans i j z hij hjz, fun hzi => hji (hR_trans j z i hjz hzi)⟩
  have hpos_cls : ∀ C ∈ classes, C ∈ pos.image cls ↔ ∀ i ∈ C, 0 < h i := by
    intro C hC
    constructor
    · intro hCP i hiC
      obtain ⟨j, hjpos, rfl⟩ := Finset.mem_image.mp hCP
      have hj0 : 0 < h j := (Finset.mem_filter.mp hjpos).2
      have hne : h i ≠ 0 := by
        intro hi0
        have hij := ((hmem_cls j i).mp hiC).2
        have eq := hhz i hi0 j hij
        subst eq; linarith
      exact lt_of_le_of_ne (hh0 i) hne.symm
    · intro hall
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall j (hcls_self j)⟩, rfl⟩
  have hltC_src_pos : ∀ C ∈ classes, ∀ D ∈ classes, ltC C D → C ∈ pos.image cls := by
    intro C hC D hD hCD
    rw [hpos_cls C hC]
    intro i hiC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
    rw [← hcls_of_mem C hC i hiC] at hCD
    obtain ⟨hij, hji⟩ := (hltC_iff i j).mp hCD
    have hne : h i ≠ 0 := by
      intro hi0
      have eq := hhz i hi0 j hij
      subst eq; exact hji (hR_refl i)
    exact lt_of_le_of_ne (hh0 i) hne.symm
  have hzero_singleton : ∀ C ∈ classes, C ∉ pos.image cls → ∃ z, C = {z} ∧ h z = 0 := by
    intro C hC hnot
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    have hi0 : h i = 0 := by
      by_contra hne
      have hpos_i : 0 < h i := lt_of_le_of_ne (hh0 i) (Ne.symm hne)
      exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos_i⟩, rfl⟩)
    refine ⟨i, ?_, hi0⟩
    ext j
    simp only [hmem_cls, Finset.mem_singleton]
    exact ⟨fun ⟨hij, _⟩ => (hhz i hi0 j hij).symm, fun e => by rw [e]; exact ⟨hR_refl i, hR_refl i⟩⟩
  have hcls_nonempty : ∀ C ∈ classes, C.Nonempty := by
    intro C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨i, hcls_self i⟩
  have hmenu_exists : ∀ t : ℚ, ∃ X : Finset (Fin k),
      (∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X) := by
    intro t
    refine ⟨Finset.univ.filter (fun i => t < β i), ?_, ?_, ?_⟩
    · intro i hi; simp [hi]
    · intro i hi; simp; linarith
    · intro i j hij hiX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiX ⊢
      rw [← hR_β i j hij]; exact hiX

  have hchain : ∀ (P : Finset (Fin k) → Prop),
      (∀ C ∈ classes, ∀ D ∈ classes, (C, D) ∈ links → P C → P D) →
      ∀ C ∈ classes, ∀ D ∈ classes, ltC C D → P C → P D := by
    intro P hstep
    suffices haux : ∀ m : ℕ, ∀ C ∈ classes, ∀ D ∈ classes,
        (classes.filter (fun M => ltC C M ∧ ltC M D)).card ≤ m → ltC C D → P C → P D by
      intro C hC D hD hlt hPC
      exact haux _ C hC D hD le_rfl hlt hPC
    intro m
    induction m with
    | zero =>
      intro C hC D hD hcard hlt hPC
      have hempty : ¬ ∃ M ∈ classes, ltC C M ∧ ltC M D := by
        rintro ⟨M, hM, h1, h2⟩
        have hpos_c : 0 < (classes.filter (fun M => ltC C M ∧ ltC M D)).card :=
          Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨hM, h1, h2⟩⟩
        omega
      exact hstep C hC D hD (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC, hD⟩, hlt, hempty⟩) hPC
    | succ m ih =>
      intro C hC D hD hcard hlt hPC
      by_cases hex : ∃ M ∈ classes, ltC C M ∧ ltC M D
      · obtain ⟨M, hM, hCM, hMD⟩ := hex
        have hsub1 : classes.filter (fun Z => ltC C Z ∧ ltC Z M) ⊂
            classes.filter (fun Z => ltC C Z ∧ ltC Z D) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun Z hZ => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hZ ⊢
            exact ⟨hZ.1, hZ.2.1, hltC_trans Z hZ.1 M hM D hD hZ.2.2 hMD⟩
          · have hMin : M ∈ classes.filter (fun Z => ltC C Z ∧ ltC Z M) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨hM, hCM, hMD⟩
            exact hltC_irrefl M hM (Finset.mem_filter.mp hMin).2.2
        have hsub2 : classes.filter (fun Z => ltC M Z ∧ ltC Z D) ⊂
            classes.filter (fun Z => ltC C Z ∧ ltC Z D) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun Z hZ => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hZ ⊢
            exact ⟨hZ.1, hltC_trans C hC M hM Z hZ.1 hCM hZ.2.1, hZ.2.2⟩
          · have hMin : M ∈ classes.filter (fun Z => ltC M Z ∧ ltC Z D) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨hM, hCM, hMD⟩
            exact hltC_irrefl M hM (Finset.mem_filter.mp hMin).2.1
        have hc1 : (classes.filter (fun Z => ltC C Z ∧ ltC Z M)).card ≤ m := by
          have := Finset.card_lt_card hsub1; omega
        have hc2 : (classes.filter (fun Z => ltC M Z ∧ ltC Z D)).card ≤ m := by
          have := Finset.card_lt_card hsub2; omega
        exact ih M hM D hD hc2 hMD (ih C hC M hM hc1 hCM hPC)
      · exact hstep C hC D hD (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC, hD⟩, hlt, hex⟩) hPC
  constructor
  ·
    rintro ⟨N, u, hbudget, hagrees⟩
    let Δ : Finset (Fin k) → ℚ := fun X =>
      (((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) -
        ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), h i
    have hΔ_menu : ∀ t X,
        ((∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)) →
        Δ X = 0 := by
      intro t X hX
      have hEq := (hagrees t X).2 hX
      have hP := (penalty_eq_zero_iff (β := β) hw t X).mpr ⟨hX.1, hX.2.1⟩
      have hsub := price_sub_target (c := c) (x := x) (w := w) (β := β) hsum N u t X
      dsimp only at hsub hP hEq
      have : Δ X + ((∑ i ∈ X, (w i : ℚ) * max 0 (t - β i)) +
          ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), (w i : ℚ) * max 0 (β i - t)) = 0 := by
        dsimp only [Δ]; linarith
      linarith
    have hΔ_not_menu : ∀ t X,
        (∀ i, t < β i → i ∈ X) → (∀ i, β i < t → i ∉ X) →
        ¬ (∀ i j, R i j → i ∈ X → j ∈ X) → 0 < Δ X := by
      intro t X h1 h2 hnotR
      have hnot_min : ¬ ∀ Y,
          (((X.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) +
            t * ((X.sum w : ℕ) : ℚ)) ≤
          (((Y.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ Y)).sum u : ℕ) : ℚ) +
            t * ((Y.sum w : ℕ) : ℚ)) := by
        intro hmin
        have hm := (hagrees t X).1.mp hmin
        exact hnotR hm.2.2
      obtain ⟨Y0, hY0⟩ := hmenu_exists t
      have hY0_eq := (hagrees t Y0).2 hY0
      have hY0_min := (hagrees t Y0).1.mpr hY0
      have hX_ge := hY0_min X
      have hX_gt : ((c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i)) <
          (((X.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) +
            t * ((X.sum w : ℕ) : ℚ)) := by
        by_contra hle
        push_neg at hle
        apply hnot_min
        intro Y
        have := hY0_min Y
        linarith
      have hP := (penalty_eq_zero_iff (β := β) hw t X).mpr ⟨h1, h2⟩
      have hsub := price_sub_target (c := c) (x := x) (w := w) (β := β) hsum N u t X
      dsimp only at hsub hP
      dsimp only [Δ]; linarith

    let L : ℚ → Finset (Fin k) := fun t => Finset.univ.filter (fun i => β i = t)
    let Ugt : ℚ → Finset (Fin k) := fun t => Finset.univ.filter (fun i => t < β i)
    let act : ℚ → Finset (Fin l) := fun t =>
      Finset.univ.filter (fun a => 0 < u a ∧ (N a ∩ L t).Nonempty ∧ ∀ i ∈ N a, t ≤ β i)
    let slice : ℚ → Fin l → Finset (Fin k) := fun t a => N a ∩ L t
    let f : ℚ → Finset (Fin k) → ℚ := fun t Y =>
      (((act t).filter (fun a => ¬ slice t a ⊆ Y)).sum u : ℕ) - ∑ i ∈ L t \ Y, h i
    have hΔ_eq_f : ∀ t (Y : Finset (Fin k)), Y ⊆ L t → Δ (Ugt t ∪ Y) = f t Y := by
      intro t Y hYL
      have hfull_menu : (∀ i, t < β i → i ∈ Ugt t ∪ L t) ∧
          (∀ i, β i < t → i ∉ Ugt t ∪ L t) ∧
          (∀ i j, R i j → i ∈ Ugt t ∪ L t → j ∈ Ugt t ∪ L t) := by
        refine ⟨fun i hi => Finset.mem_union_left _ (by simp [Ugt, hi]),
                fun i hi => by simp [Ugt, L]; constructor <;> linarith,
                fun i j hij hi => ?_⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ugt, L] at hi ⊢
        rw [← hR_β i j hij]; exact hi
      have hΔ_full : Δ (Ugt t ∪ L t) = 0 := hΔ_menu t (Ugt t ∪ L t) hfull_menu

      have hcompl_eq : Finset.univ.filter (fun i => i ∉ Ugt t ∪ Y) =
          Finset.univ.filter (fun i => i ∉ Ugt t ∪ L t) ∪ (L t \ Y) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, Ugt, L]
        constructor
        · intro hi
          by_cases hbi : β i = t
          · right; exact ⟨hbi, fun hiY => hi (Or.inr hiY)⟩
          · left; rintro (hgt | heq)
            · exact hi (Or.inl hgt)
            · exact hbi heq
        · rintro (h1 | ⟨h1, h2⟩)
          · rintro (hgt | hiY)
            · exact h1 (Or.inl hgt)
            · exact h1 (Or.inr (Finset.mem_filter.mp (hYL hiY)).2)
          · rintro (hgt | hiY)
            · linarith
            · exact h2 hiY
      have hcompl_disj : Disjoint (Finset.univ.filter (fun i => i ∉ Ugt t ∪ L t)) (L t \ Y) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, Ugt, L] at h1 h2
        exact h1 (Or.inr h2.1)
      have hh_diff : (∑ i ∈ Finset.univ.filter (fun i => i ∉ Ugt t ∪ Y), h i) =
          (∑ i ∈ Finset.univ.filter (fun i => i ∉ Ugt t ∪ L t), h i) + ∑ i ∈ L t \ Y, h i := by
        rw [hcompl_eq, Finset.sum_union hcompl_disj]

      have hu_part : (Finset.univ.filter (fun a : Fin l => ¬ N a ⊆ Ugt t ∪ Y)).sum u =
          (Finset.univ.filter (fun a : Fin l => ¬ N a ⊆ Ugt t ∪ L t)).sum u +
          ((act t).filter (fun a => ¬ slice t a ⊆ Y)).sum u := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun a : Fin l => ¬ N a ⊆ Ugt t ∪ L t))
            ((act t).filter (fun a => ¬ slice t a ⊆ Y)) := by
          rw [Finset.disjoint_left]
          intro a h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, act] at h1 h2
          apply h1
          intro i hi
          have hti := h2.1.2.2 i hi
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ugt, L]
          rcases lt_or_eq_of_le hti with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr heq.symm
        have hsub : ((Finset.univ.filter (fun a : Fin l => ¬ N a ⊆ Ugt t ∪ L t)) ∪
            ((act t).filter (fun a => ¬ slice t a ⊆ Y))) ⊆
            Finset.univ.filter (fun a : Fin l => ¬ N a ⊆ Ugt t ∪ Y) := by
          intro a ha
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, act, slice] at ha ⊢
          rcases ha with h1 | ⟨⟨_, _, _⟩, h2⟩
          · intro hsubY
            exact h1 (hsubY.trans (Finset.union_subset_union_right hYL))
          · intro hsubY
            apply h2
            intro i hi
            have hiN := (Finset.mem_inter.mp hi).1
            have hiL := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
            rcases Finset.mem_union.mp (hsubY hiN) with hgt | hY
            · have := (Finset.mem_filter.mp hgt).2; linarith
            · exact hY
        rw [← Finset.sum_union hdisj]
        symm
        apply Finset.sum_subset hsub
        intro a ha hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, act, slice] at hnot
        by_contra hu0
        have hupos : 0 < u a := Nat.pos_of_ne_zero hu0
        have hle : N a ⊆ Ugt t ∪ L t := by
          by_contra hc; exact hnot (Or.inl hc)
        have hall : ∀ i ∈ N a, t ≤ β i := by
          intro i hi
          rcases Finset.mem_union.mp (hle hi) with hgt | heq
          · exact le_of_lt (Finset.mem_filter.mp hgt).2
          · exact le_of_eq (Finset.mem_filter.mp heq).2.symm
        have hnslice : ¬ N a ∩ L t ⊆ Y := by
          intro hs
          apply ha
          intro i hi
          rcases Finset.mem_union.mp (hle hi) with hgt | heq
          · exact Finset.mem_union_left _ hgt
          · exact Finset.mem_union_right _ (hs (Finset.mem_inter.mpr ⟨hi, heq⟩))
        have hne : (N a ∩ L t).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact hnslice (hemp ▸ Finset.empty_subset Y)
        exact hnot (Or.inr ⟨⟨hupos, hne, hall⟩, hnslice⟩)
      dsimp only [Δ, f] at hΔ_full ⊢
      rw [hh_diff, hu_part, Nat.cast_add]
      linarith
    have hf_closed : ∀ t (Y : Finset (Fin k)), Y ⊆ L t → (∀ i j, R i j → i ∈ Y → j ∈ Y) → f t Y = 0 := by
      intro t Y hYL hYR
      rw [← hΔ_eq_f t Y hYL]
      apply hΔ_menu t (Ugt t ∪ Y)
      refine ⟨fun i hi => Finset.mem_union_left _ (by simp [Ugt, hi]),
              fun i hi => by
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ugt]
                rintro (h1 | h2)
                · linarith
                · have := (Finset.mem_filter.mp (hYL h2)).2; linarith,
              fun i j hij hi => ?_⟩
      rcases Finset.mem_union.mp hi with h1 | h2
      · refine Finset.mem_union_left _ ?_
        simp only [Ugt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
        rw [← hR_β i j hij]; exact h1
      · exact Finset.mem_union_right _ (hYR i j hij h2)
    have hf_not_closed : ∀ t (Y : Finset (Fin k)), Y ⊆ L t → ¬ (∀ i j, R i j → i ∈ Y → j ∈ Y) → 0 < f t Y := by
      intro t Y hYL hnotYR
      rw [← hΔ_eq_f t Y hYL]
      apply hΔ_not_menu t (Ugt t ∪ Y)
      · intro i hi; exact Finset.mem_union_left _ (by simp [Ugt, hi])
      · intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ugt]
        rintro (h1 | h2)
        · linarith
        · have := (Finset.mem_filter.mp (hYL h2)).2; linarith
      · intro hR_un
        apply hnotYR
        intro i j hij hiY
        have hiL : β i = t := (Finset.mem_filter.mp (hYL hiY)).2
        have hjL : β j = t := (hR_β i j hij).symm.trans hiL
        rcases Finset.mem_union.mp (hR_un i j hij (Finset.mem_union_right _ hiY)) with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; linarith
        · exact h2

    have hprime : ∀ t, ∀ a ∈ act t, ∀ Y1 Y2 : Finset (Fin k),
        Y1 ⊆ L t → Y2 ⊆ L t →
        (∀ i j, R i j → i ∈ Y1 → j ∈ Y1) → (∀ i j, R i j → i ∈ Y2 → j ∈ Y2) →
        slice t a ⊆ Y1 ∪ Y2 → slice t a ⊆ Y1 ∨ slice t a ⊆ Y2 := by
      intro t a ha Y1 Y2 h1L h2L h1R h2R hsub
      have hI1 := hf_closed t Y1 h1L h1R
      have hI2 := hf_closed t Y2 h2L h2R
      have hIu := hf_closed t (Y1 ∪ Y2) (Finset.union_subset h1L h2L) (fun i j hij hi => by
        rcases Finset.mem_union.mp hi with h | h
        · exact Finset.mem_union_left _ (h1R i j hij h)
        · exact Finset.mem_union_right _ (h2R i j hij h))
      have hIn := hf_closed t (Y1 ∩ Y2) (Finset.inter_subset_left.trans h1L) (fun i j hij hi => by
        rcases Finset.mem_inter.mp hi with ⟨h1, h2⟩
        exact Finset.mem_inter.mpr ⟨h1R i j hij h1, h2R i j hij h2⟩)

      have hh_cancel : (∑ i ∈ L t \ (Y1 ∩ Y2), h i) + (∑ i ∈ L t \ (Y1 ∪ Y2), h i) =
          (∑ i ∈ L t \ Y1, h i) + (∑ i ∈ L t \ Y2, h i) := by
        have hrew : ∀ Z : Finset (Fin k), (∑ i ∈ L t \ Z, h i) = ∑ i ∈ L t, if i ∉ Z then h i else 0 := by
          intro Z; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1; ext i; simp
        simp only [hrew, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i ∈ Y1 <;> by_cases h2 : i ∈ Y2 <;> simp [h1, h2]
      have hu_rew : ∀ Z : Finset (Fin k), ((((act t).filter (fun b => ¬ slice t b ⊆ Z)).sum u : ℕ) : ℚ) =
          ∑ b ∈ act t, if ¬ slice t b ⊆ Z then (u b : ℚ) else 0 := by
        intro Z; push_cast; rw [Finset.sum_filter]
      have hsum_zero : ∑ b ∈ act t,
          ((if ¬ slice t b ⊆ Y1 ∩ Y2 then (u b : ℚ) else 0) +
           (if ¬ slice t b ⊆ Y1 ∪ Y2 then (u b : ℚ) else 0) -
           (if ¬ slice t b ⊆ Y1 then (u b : ℚ) else 0) -
           (if ¬ slice t b ⊆ Y2 then (u b : ℚ) else 0)) = 0 := by
        have h0 : f t (Y1 ∩ Y2) + f t (Y1 ∪ Y2) - f t Y1 - f t Y2 = 0 := by linarith
        dsimp only [f] at h0
        simp only [hu_rew] at h0
        have hlin : (∑ b ∈ act t, if ¬ slice t b ⊆ Y1 ∩ Y2 then (u b : ℚ) else 0) +
            (∑ b ∈ act t, if ¬ slice t b ⊆ Y1 ∪ Y2 then (u b : ℚ) else 0) -
            (∑ b ∈ act t, if ¬ slice t b ⊆ Y1 then (u b : ℚ) else 0) -
            (∑ b ∈ act t, if ¬ slice t b ⊆ Y2 then (u b : ℚ) else 0) = 0 := by linarith
        simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib] using hlin
      have hnonpos : ∀ b ∈ act t,
          ((if ¬ slice t b ⊆ Y1 ∩ Y2 then (u b : ℚ) else 0) +
           (if ¬ slice t b ⊆ Y1 ∪ Y2 then (u b : ℚ) else 0) -
           (if ¬ slice t b ⊆ Y1 then (u b : ℚ) else 0) -
           (if ¬ slice t b ⊆ Y2 then (u b : ℚ) else 0)) ≤ 0 := by
        intro b _
        by_cases hb1 : slice t b ⊆ Y1 <;> by_cases hb2 : slice t b ⊆ Y2
        · have hbn : slice t b ⊆ Y1 ∩ Y2 := Finset.subset_inter hb1 hb2
          have hbu : slice t b ⊆ Y1 ∪ Y2 := hb1.trans Finset.subset_union_left
          simp [hb1, hb2, hbn, hbu]
        · have hbn : ¬ slice t b ⊆ Y1 ∩ Y2 := fun h => hb2 (h.trans Finset.inter_subset_right)
          have hbu : slice t b ⊆ Y1 ∪ Y2 := hb1.trans Finset.subset_union_left
          simp [hb1, hb2, hbn, hbu]
        · have hbn : ¬ slice t b ⊆ Y1 ∩ Y2 := fun h => hb1 (h.trans Finset.inter_subset_left)
          have hbu : slice t b ⊆ Y1 ∪ Y2 := hb2.trans Finset.subset_union_right
          simp [hb1, hb2, hbn, hbu]
        · have hbn : ¬ slice t b ⊆ Y1 ∩ Y2 := fun h => hb1 (h.trans Finset.inter_subset_left)
          by_cases hbu : slice t b ⊆ Y1 ∪ Y2
          · simp [hb1, hb2, hbn, hbu]
          · simp [hb1, hb2, hbn, hbu]
      by_contra hneither
      push_neg at hneither
      have ha_neg : ((if ¬ slice t a ⊆ Y1 ∩ Y2 then (u a : ℚ) else 0) +
          (if ¬ slice t a ⊆ Y1 ∪ Y2 then (u a : ℚ) else 0) -
          (if ¬ slice t a ⊆ Y1 then (u a : ℚ) else 0) -
          (if ¬ slice t a ⊆ Y2 then (u a : ℚ) else 0)) < 0 := by
        have hbn : ¬ slice t a ⊆ Y1 ∩ Y2 := fun h => hneither.1 (h.trans Finset.inter_subset_left)
        have hua : (0 : ℚ) < (u a : ℚ) := Nat.cast_pos.mpr (Finset.mem_filter.mp ha).2.1
        simp only [hbn, hsub, hneither.1, hneither.2, not_false_eq_true, not_true_eq_false, ↓reduceIte]
        linarith
      have hneg_sum : ∑ b ∈ act t,
          ((if ¬ slice t b ⊆ Y1 ∩ Y2 then (u b : ℚ) else 0) +
           (if ¬ slice t b ⊆ Y1 ∪ Y2 then (u b : ℚ) else 0) -
           (if ¬ slice t b ⊆ Y1 then (u b : ℚ) else 0) -
           (if ¬ slice t b ⊆ Y2 then (u b : ℚ) else 0)) < 0 := by
        have hlt := Finset.sum_lt_sum (f := fun b =>
          (if ¬ slice t b ⊆ Y1 ∩ Y2 then (u b : ℚ) else 0) +
          (if ¬ slice t b ⊆ Y1 ∪ Y2 then (u b : ℚ) else 0) -
          (if ¬ slice t b ⊆ Y1 then (u b : ℚ) else 0) -
          (if ¬ slice t b ⊆ Y2 then (u b : ℚ) else 0)) (g := fun _ => (0 : ℚ))
          hnonpos ⟨a, ha, ha_neg⟩
        simpa using hlt
      linarith

    have hmin_elem : ∀ t, ∀ a ∈ act t, ∃ i ∈ slice t a, ∀ j ∈ slice t a, R i j := by
      intro t a ha
      let up : Fin k → Finset (Fin k) := fun i => Finset.univ.filter (fun j => R i j)
      have hupL : ∀ i ∈ L t, up i ⊆ L t := by
        intro i hi j hj
        have hbi : β i = t := (Finset.mem_filter.mp hi).2
        have hij : R i j := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hR_β i j hij).symm.trans hbi⟩
      have hupR : ∀ i, ∀ j z, R j z → j ∈ up i → z ∈ up i := by
        intro i j z hjz hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hR_trans i j z (Finset.mem_filter.mp hj).2 hjz⟩
      have hgen : ∀ T : Finset (Fin k), T.Nonempty → T ⊆ L t → slice t a ⊆ T.biUnion up →
          ∃ i ∈ T, slice t a ⊆ up i := by
        intro T hTne
        induction T using Finset.induction_on with
        | empty => simp at hTne
        | insert x T' hx ih =>
          intro hsubL hsubU
          by_cases hT' : T'.Nonempty
          · rw [Finset.biUnion_insert] at hsubU
            have hT'L : T'.biUnion up ⊆ L t := by
              intro j hj
              obtain ⟨y, hyT', hjy⟩ := Finset.mem_biUnion.mp hj
              exact hupL y (hsubL (Finset.mem_insert_of_mem hyT')) hjy
            have hT'R : ∀ j z, R j z → j ∈ T'.biUnion up → z ∈ T'.biUnion up := by
              intro j z hjz hj
              obtain ⟨y, hyT', hjy⟩ := Finset.mem_biUnion.mp hj
              exact Finset.mem_biUnion.mpr ⟨y, hyT', hupR y j z hjz hjy⟩
            rcases hprime t a ha (up x) (T'.biUnion up)
                (hupL x (hsubL (Finset.mem_insert_self x T'))) hT'L (hupR x) hT'R hsubU with h1 | h2
            · exact ⟨x, Finset.mem_insert_self x T', h1⟩
            · obtain ⟨y, hyT', hsuby⟩ := ih hT' (fun z hz => hsubL (Finset.mem_insert_of_mem hz)) h2
              exact ⟨y, Finset.mem_insert_of_mem hyT', hsuby⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hT'
            subst hT'
            rw [show insert x ∅ = {x} from rfl, Finset.singleton_biUnion] at hsubU
            exact ⟨x, Finset.mem_insert_self x ∅, hsubU⟩
      have hne : (slice t a).Nonempty := (Finset.mem_filter.mp ha).2.2.1
      have hsubL : slice t a ⊆ L t := Finset.inter_subset_right
      have hsubU : slice t a ⊆ (slice t a).biUnion up := fun j hj =>
        Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hR_refl j⟩⟩
      obtain ⟨i, hi, hsub⟩ := hgen (slice t a) hne hsubL hsubU
      exact ⟨i, hi, fun j hj => (Finset.mem_filter.mp (hsub hj)).2⟩

    have hact_uniq : ∀ t1 t2 a, a ∈ act t1 → a ∈ act t2 → t1 = t2 := by
      intro t1 t2 a h1 h2
      obtain ⟨i1, hi1⟩ := (Finset.mem_filter.mp h1).2.2.1
      obtain ⟨i2, hi2⟩ := (Finset.mem_filter.mp h2).2.2.1
      have h1N := (Finset.mem_inter.mp hi1).1
      have h1L := (Finset.mem_filter.mp (Finset.mem_inter.mp hi1).2).2
      have h2N := (Finset.mem_inter.mp hi2).1
      have h2L := (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).2).2
      have hle1 := (Finset.mem_filter.mp h1).2.2.2 i2 h2N
      have hle2 := (Finset.mem_filter.mp h2).2.2.2 i1 h1N
      linarith

    have hcls_of_act : ∀ t, ∀ a ∈ act t,
        ∃ C ∈ classes, (∀ i ∈ slice t a, ∃ x ∈ C, R x i) ∧ (slice t a ∩ C).Nonempty := by
      intro t a ha
      obtain ⟨i, hi, hmin⟩ := hmin_elem t a ha
      exact ⟨cls i, Finset.mem_image_of_mem cls (Finset.mem_univ i),
        fun j hj => ⟨i, hcls_self i, hmin j hj⟩, ⟨i, Finset.mem_inter.mpr ⟨hi, hcls_self i⟩⟩⟩

    have hcls_act_uniq : ∀ t a C1 C2, C1 ∈ classes → C2 ∈ classes →
        (∀ i ∈ slice t a, ∃ x ∈ C1, R x i) → (slice t a ∩ C1).Nonempty →
        (∀ i ∈ slice t a, ∃ x ∈ C2, R x i) → (slice t a ∩ C2).Nonempty → C1 = C2 := by
      intro t a C1 C2 hC1 hC2 h1all ⟨j1, hj1⟩ h2all ⟨j2, hj2⟩
      obtain ⟨x2, hx2C2, hx2j1⟩ := h2all j1 (Finset.mem_inter.mp hj1).1
      obtain ⟨x1, hx1C1, hx1j2⟩ := h1all j2 (Finset.mem_inter.mp hj2).1
      have hC1_eq := hcls_of_mem C1 hC1 j1 (Finset.mem_inter.mp hj1).2
      have hC2_eq := hcls_of_mem C2 hC2 j2 (Finset.mem_inter.mp hj2).2
      have hx1j1 : R j1 x1 := ((hmem_cls j1 x1).mp (hC1_eq.symm ▸ hx1C1)).1
      have hx2j2 : R j2 x2 := ((hmem_cls j2 x2).mp (hC2_eq.symm ▸ hx2C2)).1
      have hj1j2 : R j1 j2 := hR_trans j1 x1 j2 hx1j1 hx1j2
      have hj2j1 : R j2 j1 := hR_trans j2 x2 j1 hx2j2 hx2j1
      rw [← hC1_eq, ← hC2_eq]
      exact hcls_eq j1 j2 hj1j2 hj2j1

    let isAct : Fin l → Prop := fun a => ∃ t, a ∈ act t
    let tag : Fin l → Finset (Fin k) := fun a =>
      if h : isAct a then
        let t := Classical.choose h
        Classical.choose (hcls_of_act t a (Classical.choose_spec h))
      else ∅
    have htag_spec : ∀ t, ∀ a ∈ act t,
        tag a ∈ classes ∧ (∀ i ∈ slice t a, ∃ x ∈ tag a, R x i) ∧ (slice t a ∩ tag a).Nonempty := by
      intro t a ha
      have his : isAct a := ⟨t, ha⟩
      have hteq : Classical.choose his = t := hact_uniq _ t a (Classical.choose_spec his) ha
      dsimp only [tag]
      rw [dif_pos his]
      have hsp := Classical.choose_spec (hcls_of_act (Classical.choose his) a (Classical.choose_spec his))
      have hslice_eq : slice (Classical.choose his) a = slice t a := congrArg (fun q => slice q a) hteq
      exact ⟨hsp.1, fun i hi => hsp.2.1 i (hslice_eq.symm ▸ hi), hslice_eq ▸ hsp.2.2⟩
    have htag_eq_of : ∀ t, ∀ a ∈ act t, ∀ C ∈ classes,
        (∀ i ∈ slice t a, ∃ x ∈ C, R x i) → (slice t a ∩ C).Nonempty → tag a = C := by
      intro t a ha C hC h1 h2
      obtain ⟨hT, hT1, hT2⟩ := htag_spec t a ha
      exact hcls_act_uniq t a (tag a) C hT hC hT1 hT2 h1 h2

    have hslice_sub_iff : ∀ t, ∀ a ∈ act t, ∀ Y : Finset (Fin k), (∀ i j, R i j → i ∈ Y → j ∈ Y) →
        (slice t a ⊆ Y ↔ tag a ⊆ Y) := by
      intro t a ha Y hYR
      obtain ⟨hT, hT1, ⟨x0, hx0⟩⟩ := htag_spec t a ha
      constructor
      · intro hsub y hyT
        have hx0T := (Finset.mem_inter.mp hx0).2
        have hx0Y := hsub (Finset.mem_inter.mp hx0).1
        have hRx0y : R x0 y := ((hmem_cls x0 y).mp (hcls_of_mem (tag a) hT x0 hx0T ▸ hyT)).1
        exact hYR x0 y hRx0y hx0Y
      · intro hsub i hi
        obtain ⟨x, hxT, hxi⟩ := hT1 i hi
        exact hYR x i hxi (hsub hxT)

    have hβ_const : ∀ C ∈ classes, ∀ i ∈ C, ∀ j ∈ C, β i = β j := by
      intro C hC i hi j hj
      have hij : R i j := ((hmem_cls i j).mp (hcls_of_mem C hC i hi ▸ hj)).1
      exact hR_β i j hij
    have hmass : ∀ C ∈ classes, ∀ i0 ∈ C,
        ((((act (β i0)).filter (fun a => tag a = C)).sum u : ℕ) : ℚ) = C.sum h := by
      intro C hC i0 hi0
      let t := β i0
      let U : Finset (Fin k) := Finset.univ.filter (fun j => R i0 j)
      let Us : Finset (Fin k) := U \ C
      have hUL : U ⊆ L t := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hR_β i0 j (Finset.mem_filter.mp hj).2).symm⟩
      have hUR : ∀ x y, R x y → x ∈ U → y ∈ U := fun x y hxy hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hR_trans i0 x y (Finset.mem_filter.mp hx).2 hxy⟩
      have hUsL : Us ⊆ L t := Finset.sdiff_subset.trans hUL
      have hUsR : ∀ x y, R x y → x ∈ Us → y ∈ Us := by
        intro x y hxy hx
        obtain ⟨hxU, hxC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hUR x y hxy hxU, fun hyC => hxC ?_⟩
        rw [← hcls_of_mem C hC i0 hi0] at hyC ⊢
        obtain ⟨_, hyi0⟩ := (hmem_cls i0 y).mp hyC
        exact (hmem_cls i0 x).mpr ⟨(Finset.mem_filter.mp hxU).2, hR_trans x y i0 hxy hyi0⟩
      have hCsubU : C ⊆ U := by
        intro j hj
        rw [← hcls_of_mem C hC i0 hi0] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ((hmem_cls i0 j).mp hj).1⟩
      have hfU : f t U = 0 := hf_closed t U hUL hUR
      have hfUs : f t Us = 0 := hf_closed t Us hUsL hUsR
      have hdiff_L : L t \ Us = (L t \ U) ∪ C := by
        ext j; simp only [Us, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hjL, hjUs⟩
          by_cases hjU : j ∈ U
          · right; by_contra hjC; exact hjUs ⟨hjU, hjC⟩
          · left; exact ⟨hjL, hjU⟩
        · rintro (⟨hjL, hjU⟩ | hjC)
          · exact ⟨hjL, fun h => hjU h.1⟩
          · exact ⟨hUL (hCsubU hjC), fun h => h.2 hjC⟩
      have hdiff_disj : Disjoint (L t \ U) C := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (hCsubU h2)
      have hh_eq : ∑ j ∈ L t \ Us, h j = (∑ j ∈ L t \ U, h j) + C.sum h := by
        rw [hdiff_L, Finset.sum_union hdiff_disj]
      have hfilt_eq : (act t).filter (fun a => ¬ slice t a ⊆ Us) =
          ((act t).filter (fun a => ¬ slice t a ⊆ U)) ∪ ((act t).filter (fun a => tag a = C)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨ha, hnUs⟩
          by_cases hU : slice t a ⊆ U
          · right; refine ⟨ha, ?_⟩
            have hTU : tag a ⊆ U := (hslice_sub_iff t a ha U hUR).mp hU
            have hnTUs : ¬ tag a ⊆ Us := fun h => hnUs ((hslice_sub_iff t a ha Us hUsR).mpr h)
            obtain ⟨z, hzT, hzUs⟩ := Finset.not_subset.mp hnTUs
            have hzC : z ∈ C := by
              by_contra hc; exact hzUs (Finset.mem_sdiff.mpr ⟨hTU hzT, hc⟩)
            have hT := (htag_spec t a ha).1
            exact (hcls_of_mem (tag a) hT z hzT).symm.trans (hcls_of_mem C hC z hzC)
          · left; exact ⟨ha, hU⟩
        · rintro (⟨ha, hnU⟩ | ⟨ha, htag⟩)
          · exact ⟨ha, fun h => hnU (h.trans Finset.sdiff_subset)⟩
          · refine ⟨ha, fun hUs => ?_⟩
            have hTUs : tag a ⊆ Us := (hslice_sub_iff t a ha Us hUsR).mp hUs
            rw [htag] at hTUs
            exact (Finset.mem_sdiff.mp (hTUs hi0)).2 hi0
      have hfilt_disj : Disjoint ((act t).filter (fun a => ¬ slice t a ⊆ U))
          ((act t).filter (fun a => tag a = C)) := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_filter] at h1 h2
        apply h1.2
        rw [hslice_sub_iff t a h1.1 U hUR, h2.2]
        exact hCsubU
      have hu_eq : (((act t).filter (fun a => ¬ slice t a ⊆ Us)).sum u : ℕ) =
          (((act t).filter (fun a => ¬ slice t a ⊆ U)).sum u : ℕ) +
          (((act t).filter (fun a => tag a = C)).sum u : ℕ) := by
        rw [hfilt_eq, Finset.sum_union hfilt_disj]
      dsimp only [f] at hfU hfUs
      rw [hh_eq, hu_eq, Nat.cast_add] at hfUs
      linarith

    have hcard_l : (pos.image cls).card ≤ l := by
      have hex_a : ∀ C ∈ pos.image cls, ∃ a : Fin l, tag a = C := by
        intro C hCP
        obtain ⟨i0, hi0p, rfl⟩ := Finset.mem_image.mp hCP
        have hi0_pos : 0 < h i0 := (Finset.mem_filter.mp hi0p).2
        have hC_pos : 0 < (cls i0).sum h := by
          have h1 := Finset.single_le_sum (f := h) (fun j _ => hh0 j) (hcls_self i0)
          linarith
        have hm := hmass (cls i0) (Finset.mem_image_of_mem cls (Finset.mem_univ i0)) i0 (hcls_self i0)
        have hne : ((act (β i0)).filter (fun a => tag a = cls i0)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty, Nat.cast_zero] at hm
          linarith
        obtain ⟨a, ha⟩ := hne
        exact ⟨a, (Finset.mem_filter.mp ha).2⟩
      have hsub_img : pos.image cls ⊆ Finset.univ.image tag := fun C hC => by
        obtain ⟨a, ha⟩ := hex_a C hC
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
      calc (pos.image cls).card ≤ (Finset.univ.image tag).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_image_le
        _ = l := Fintype.card_fin l

    have hpos_hit : ∀ i ∈ pos, ∃ a : Fin l, tag a = cls i ∧ i ∈ N a := by
      intro i hipos
      have hi0 : 0 < h i := (Finset.mem_filter.mp hipos).2
      let C := cls i
      have hC : C ∈ classes := Finset.mem_image_of_mem cls (Finset.mem_univ i)
      let t := β i
      let U : Finset (Fin k) := Finset.univ.filter (fun j => R i j)
      have hUL : U ⊆ L t := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hR_β i j (Finset.mem_filter.mp hj).2).symm⟩
      have hUR : ∀ x y, R x y → x ∈ U → y ∈ U := fun x y hxy hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hR_trans i x y (Finset.mem_filter.mp hx).2 hxy⟩
      let Y : Finset (Fin k) := U.erase i
      have hYL : Y ⊆ L t := (Finset.erase_subset i U).trans hUL
      have hU_mem : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hR_refl i⟩
      have hfY_ge : 0 ≤ f t Y := by
        by_cases hYR : ∀ x y, R x y → x ∈ Y → y ∈ Y
        · rw [hf_closed t Y hYL hYR]
        · exact le_of_lt (hf_not_closed t Y hYL hYR)
      have hfU : f t U = 0 := hf_closed t U hUL hUR
      have hdiff_L : L t \ Y = insert i (L t \ U) := by
        ext j; simp only [Y, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hjL, hnot⟩
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨hjL, fun hjU => hnot ⟨hji, hjU⟩⟩
        · rintro (rfl | ⟨hjL, hjU⟩)
          · exact ⟨hUL hU_mem, fun h => h.1 rfl⟩
          · exact ⟨hjL, fun h => hjU h.2⟩
      have hni : i ∉ L t \ U := fun h => (Finset.mem_sdiff.mp h).2 hU_mem
      have hh_eq : ∑ j ∈ L t \ Y, h j = (∑ j ∈ L t \ U, h j) + h i := by
        rw [hdiff_L, Finset.sum_insert hni, add_comm]
      have hfilt_eq : (act t).filter (fun a => ¬ slice t a ⊆ Y) =
          ((act t).filter (fun a => ¬ slice t a ⊆ U)) ∪
          ((act t).filter (fun a => slice t a ⊆ U ∧ i ∈ slice t a)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨ha, hnY⟩
          by_cases hU : slice t a ⊆ U
          · right; refine ⟨ha, hU, ?_⟩
            by_contra hni_a
            exact hnY fun z hz => Finset.mem_erase.mpr ⟨fun e => hni_a (e ▸ hz), hU hz⟩
          · left; exact ⟨ha, hU⟩
        · rintro (⟨ha, hnU⟩ | ⟨ha, _, hia⟩)
          · exact ⟨ha, fun h => hnU (h.trans (Finset.erase_subset i U))⟩
          · exact ⟨ha, fun h => (Finset.mem_erase.mp (h hia)).1 rfl⟩
      have hfilt_disj : Disjoint ((act t).filter (fun a => ¬ slice t a ⊆ U))
          ((act t).filter (fun a => slice t a ⊆ U ∧ i ∈ slice t a)) := by
        rw [Finset.disjoint_left]; intro a h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
      have hu_eq : (((act t).filter (fun a => ¬ slice t a ⊆ Y)).sum u : ℕ) =
          (((act t).filter (fun a => ¬ slice t a ⊆ U)).sum u : ℕ) +
          (((act t).filter (fun a => slice t a ⊆ U ∧ i ∈ slice t a)).sum u : ℕ) := by
        rw [hfilt_eq, Finset.sum_union hfilt_disj]
      dsimp only [f] at hfU hfY_ge
      rw [hh_eq, hu_eq, Nat.cast_add] at hfY_ge
      have hpos_sum : (0 : ℚ) < (((act t).filter (fun a => slice t a ⊆ U ∧ i ∈ slice t a)).sum u : ℕ) := by
        linarith
      have hne : ((act t).filter (fun a => slice t a ⊆ U ∧ i ∈ slice t a)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty, Nat.cast_zero] at hpos_sum
        linarith
      obtain ⟨a, ha⟩ := hne
      obtain ⟨hact, hsubU, hia⟩ := Finset.mem_filter.mp ha
      refine ⟨a, ?_, (Finset.mem_inter.mp hia).1⟩
      apply htag_eq_of t a hact C hC
      · intro j hj
        exact ⟨i, hcls_self i, (Finset.mem_filter.mp (hsubU hj)).2⟩
      · exact ⟨i, Finset.mem_inter.mpr ⟨hia, hcls_self i⟩⟩

    have hlink_hit : ∀ e ∈ links, ∃ a : Fin l, tag a = e.1 ∧ ∃ j ∈ e.2, j ∈ N a := by
      rintro ⟨C, D⟩ he
      obtain ⟨hCD_prod, hltCD, hnoMid⟩ := Finset.mem_filter.mp he
      obtain ⟨hC, hD⟩ := Finset.mem_product.mp hCD_prod
      obtain ⟨i0, hi0C⟩ := hcls_nonempty C hC
      obtain ⟨j0, hj0D⟩ := hcls_nonempty D hD
      have hC_eq : cls i0 = C := hcls_of_mem C hC i0 hi0C
      have hD_eq : cls j0 = D := hcls_of_mem D hD j0 hj0D
      rw [← hC_eq, ← hD_eq] at hltCD
      obtain ⟨hi0j0, hj0i0⟩ := (hltC_iff i0 j0).mp hltCD
      let t := β i0
      have hβj0 : β j0 = t := (hR_β i0 j0 hi0j0).symm
      let U : Finset (Fin k) := Finset.univ.filter (fun z => R i0 z)
      have hUL : U ⊆ L t := fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, (hR_β i0 z (Finset.mem_filter.mp hz).2).symm⟩
      have hUR : ∀ x y, R x y → x ∈ U → y ∈ U := fun x y hxy hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hR_trans i0 x y (Finset.mem_filter.mp hx).2 hxy⟩
      have hDsubU : D ⊆ U := by
        intro z hz
        rw [← hD_eq] at hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hR_trans i0 j0 z hi0j0 ((hmem_cls j0 z).mp hz).1⟩
      have hCneD : C ≠ D := by intro e; rw [hC_eq, hD_eq, e] at hltCD; exact hltC_irrefl D hD hltCD
      let Y : Finset (Fin k) := U \ D
      have hYL : Y ⊆ L t := Finset.sdiff_subset.trans hUL
      have hnotYR : ¬ (∀ x y, R x y → x ∈ Y → y ∈ Y) := by
        intro hYR
        have hi0Y : i0 ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hR_refl i0⟩,
          fun hi0D => hCneD (hC_eq.symm.trans (hcls_of_mem D hD i0 hi0D))⟩
        exact (Finset.mem_sdiff.mp (hYR i0 j0 hi0j0 hi0Y)).2 hj0D
      have hfY_pos : 0 < f t Y := hf_not_closed t Y hYL hnotYR
      have hfU : f t U = 0 := hf_closed t U hUL hUR
      have hdiff_L : L t \ Y = (L t \ U) ∪ D := by
        ext z; simp only [Y, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hzL, hnot⟩
          by_cases hzU : z ∈ U
          · right; by_contra hzD; exact hnot ⟨hzU, hzD⟩
          · left; exact ⟨hzL, hzU⟩
        · rintro (⟨hzL, hzU⟩ | hzD)
          · exact ⟨hzL, fun h => hzU h.1⟩
          · exact ⟨hUL (hDsubU hzD), fun h => h.2 hzD⟩
      have hdiff_disj : Disjoint (L t \ U) D := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (hDsubU h2)
      have hh_eq : ∑ z ∈ L t \ Y, h z = (∑ z ∈ L t \ U, h z) + D.sum h := by
        rw [hdiff_L, Finset.sum_union hdiff_disj]

      let G := (act t).filter (fun a => tag a = C ∧ (slice t a ∩ D).Nonempty)
      have hfilt_eq : (act t).filter (fun a => ¬ slice t a ⊆ Y) =
          ((act t).filter (fun a => ¬ slice t a ⊆ U)) ∪
          ((act t).filter (fun a => tag a = D)) ∪ G := by
        ext a; simp only [G, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨ha, hnY⟩
          by_cases hU : slice t a ⊆ U
          · have hhitD : (slice t a ∩ D).Nonempty := by
              obtain ⟨z, hza, hzY⟩ := Finset.not_subset.mp hnY
              have hzD : z ∈ D := by
                by_contra hc; exact hzY (Finset.mem_sdiff.mpr ⟨hU hza, hc⟩)
              exact ⟨z, Finset.mem_inter.mpr ⟨hza, hzD⟩⟩
            obtain ⟨hTa, hTa1, ⟨x0, hx0⟩⟩ := htag_spec t a ha
            have hx0U : R i0 x0 := (Finset.mem_filter.mp (hU (Finset.mem_inter.mp hx0).1)).2
            obtain ⟨y0, hy0⟩ := hhitD
            obtain ⟨x1, hx1T, hx1y0⟩ := hTa1 y0 (Finset.mem_inter.mp hy0).1
            have hx0x1 : R x0 x1 := ((hmem_cls x0 x1).mp (hcls_of_mem (tag a) hTa x0 (Finset.mem_inter.mp hx0).2 ▸ hx1T)).1
            have hx0y0 : R x0 y0 := hR_trans x0 x1 y0 hx0x1 hx1y0
            have hy0j0 : R y0 j0 := ((hmem_cls j0 y0).mp (hD_eq ▸ (Finset.mem_inter.mp hy0).2)).2
            have hx0j0 : R x0 j0 := hR_trans x0 y0 j0 hx0y0 hy0j0
            have hT_eq : cls x0 = tag a := hcls_of_mem (tag a) hTa x0 (Finset.mem_inter.mp hx0).2
            by_cases hDtag : tag a = D
            · exact Or.inl (Or.inr ⟨ha, hDtag⟩)
            · by_cases hCtag : tag a = C
              · exact Or.inr ⟨ha, hCtag, ⟨y0, hy0⟩⟩
              · exfalso
                apply hnoMid
                refine ⟨tag a, hTa, ?_, ?_⟩
                · rw [← hC_eq, ← hT_eq, hltC_iff]
                  exact ⟨hx0U, fun hx0i0 => hCtag (hT_eq.symm.trans ((hcls_eq x0 i0 hx0i0 hx0U).trans hC_eq))⟩
                · rw [← hT_eq, ← hD_eq, hltC_iff]
                  exact ⟨hx0j0, fun hj0x0 => hDtag (hT_eq.symm.trans ((hcls_eq x0 j0 hx0j0 hj0x0).trans hD_eq))⟩
          · exact Or.inl (Or.inl ⟨ha, hU⟩)
        · rintro ((⟨ha, hnU⟩ | ⟨ha, hDtag⟩) | ⟨ha, _, ⟨z, hz⟩⟩)
          · exact ⟨ha, fun h => hnU (h.trans Finset.sdiff_subset)⟩
          · refine ⟨ha, fun hY => ?_⟩
            obtain ⟨_, _, ⟨z, hz⟩⟩ := htag_spec t a ha
            rw [hDtag] at hz
            exact (Finset.mem_sdiff.mp (hY (Finset.mem_inter.mp hz).1)).2 (Finset.mem_inter.mp hz).2
          · exact ⟨ha, fun hY => (Finset.mem_sdiff.mp (hY (Finset.mem_inter.mp hz).1)).2 (Finset.mem_inter.mp hz).2⟩
      have hd1 : Disjoint ((act t).filter (fun a => ¬ slice t a ⊆ U)) ((act t).filter (fun a => tag a = D)) := by
        rw [Finset.disjoint_left]; intro a h1 h2
        simp only [Finset.mem_filter] at h1 h2
        apply h1.2
        rw [hslice_sub_iff t a h1.1 U hUR, h2.2]
        exact hDsubU
      have hd2 : Disjoint (((act t).filter (fun a => ¬ slice t a ⊆ U)) ∪ ((act t).filter (fun a => tag a = D))) G := by
        rw [Finset.disjoint_left]; intro a h1 h2
        simp only [G, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨ha, hnU⟩ | ⟨_, hDtag⟩
        · apply hnU
          rw [hslice_sub_iff t a ha U hUR, h2.2.1]
          intro z hz
          rw [← hC_eq] at hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, ((hmem_cls i0 z).mp hz).1⟩
        · exact hCneD (h2.2.1.symm.trans hDtag)
      have hu_eq : (((act t).filter (fun a => ¬ slice t a ⊆ Y)).sum u : ℕ) =
          (((act t).filter (fun a => ¬ slice t a ⊆ U)).sum u : ℕ) +
          (((act t).filter (fun a => tag a = D)).sum u : ℕ) +
          (G.sum u : ℕ) := by
        rw [hfilt_eq, Finset.sum_union hd2, Finset.sum_union hd1]
      have hmD := hmass D hD j0 hj0D
      rw [hβj0] at hmD
      dsimp only [f] at hfU hfY_pos
      rw [hh_eq, hu_eq, Nat.cast_add, Nat.cast_add] at hfY_pos
      have hGpos : (0 : ℚ) < (G.sum u : ℕ) := by linarith
      have hGne : G.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty, Nat.cast_zero] at hGpos
        linarith
      obtain ⟨a, ha⟩ := hGne
      obtain ⟨_, htagC, ⟨j, hj⟩⟩ := Finset.mem_filter.mp ha
      exact ⟨a, htagC, j, (Finset.mem_inter.mp hj).2, (Finset.mem_inter.mp (Finset.mem_inter.mp hj).1).1⟩

    have hcard_edges : pos.card + links.card ≤ ∑ a : Fin l, (N a).card := by
      let E : Finset (Fin l × Fin k) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.2 ∈ N p.1)
      have hEcard : E.card = ∑ a : Fin l, (N a).card := by
        have h1 : E = Finset.univ.biUnion (fun a : Fin l => (N a).image (fun j => (a, j))) := by
          ext ⟨a, j⟩; simp [E]
        rw [h1, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ => ?_
          exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        · intro a1 _ a2 _ hne
          change Disjoint ((N a1).image (fun j => (a1, j))) ((N a2).image (fun j => (a2, j)))
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨j2, _, hEq⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj hEq).1.symm
      rw [← hEcard]
      let fPos : {i // i ∈ pos} → Fin l × Fin k := fun ⟨i, hi⟩ => (Classical.choose (hpos_hit i hi), i)
      let fLink : {e // e ∈ links} → Fin l × Fin k := fun ⟨e, he⟩ =>
        (Classical.choose (hlink_hit e he), Classical.choose (Classical.choose_spec (hlink_hit e he)).2)
      let E1 := pos.attach.image fPos
      let E2 := links.attach.image fLink
      have hE1_card : E1.card = pos.card := by
        rw [Finset.card_image_of_injective _ (fun ⟨i1, _⟩ ⟨i2, _⟩ hEq =>
          Subtype.ext (Prod.mk.inj hEq).2), Finset.card_attach]
      have hE2_card : E2.card = links.card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hEq
        have hEq' := Prod.mk.inj hEq
        have ha1 := (Classical.choose_spec (hlink_hit e1 he1)).1
        have ha2 := (Classical.choose_spec (hlink_hit e2 he2)).1
        have hj1 := (Classical.choose_spec (Classical.choose_spec (hlink_hit e1 he1)).2).1
        have hj2 := (Classical.choose_spec (Classical.choose_spec (hlink_hit e2 he2)).2).1
        have hD1 := (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).2
        have hD2 := (Finset.mem_product.mp (Finset.mem_filter.mp he2).1).2
        have hfst : e1.1 = e2.1 := ha1.symm.trans (hEq'.1 ▸ ha2)
        have hsnd : e1.2 = e2.2 :=
          (hcls_of_mem e1.2 hD1 _ hj1).symm.trans (hEq'.2 ▸ hcls_of_mem e2.2 hD2 _ hj2)
        exact Subtype.ext (Prod.ext hfst hsnd)
      have hE1_sub : E1 ⊆ E := by
        intro p hp
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hp
        simp only [E, fPos, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact (Classical.choose_spec (hpos_hit i hi)).2
      have hE2_sub : E2 ⊆ E := by
        intro p hp
        obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hp
        simp only [E, fLink, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact (Classical.choose_spec (Classical.choose_spec (hlink_hit e he)).2).2
      have hE_disj : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨⟨e, he⟩, _, hEq⟩ := Finset.mem_image.mp hp2
        have hEq' := Prod.mk.inj hEq
        have ha1 := (Classical.choose_spec (hpos_hit i hi)).1
        have ha2 := (Classical.choose_spec (hlink_hit e he)).1
        have hj2 := (Classical.choose_spec (Classical.choose_spec (hlink_hit e he)).2).1
        have hC := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
        have hD := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
        have hEqCD : e.1 = e.2 := by
          have h1 : e.1 = cls i := ha2.symm.trans (hEq'.1 ▸ ha1)
          have h2 : cls i = e.2 := hEq'.2 ▸ hcls_of_mem e.2 hD _ hj2
          exact h1.trans h2
        exact hltC_irrefl e.1 hC (hEqCD ▸ (Finset.mem_filter.mp he).2.1)
      calc pos.card + links.card = E1.card + E2.card := by rw [hE1_card, hE2_card]
        _ = (E1 ∪ E2).card := (Finset.card_union_of_disjoint hE_disj).symm
        _ ≤ E.card := Finset.card_le_card (Finset.union_subset hE1_sub hE2_sub)
    exact ⟨hcard_l, le_trans hcard_edges hbudget⟩
  ·
    rintro ⟨hl, hE⟩
    let P := pos.image cls
    have hP_sub : P ⊆ classes := Finset.image_subset_image (Finset.subset_univ pos)
    by_cases hk : k = 0
    · subst hk
      refine ⟨fun _ => ∅, fun _ => 0, by simp, ?_⟩
      intro t X
      have hXempty : X = ∅ := Finset.eq_empty_of_isEmpty X
      have hc0 : (c : ℚ) = 0 := by rw [← hsum]; simp
      constructor
      · constructor
        · intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        · intro _ Y; simp [Finset.eq_empty_of_isEmpty Y, hXempty]
      · intro _; simp [hXempty, hc0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      let rep : Finset (Fin k) → Fin k := fun C =>
        if hC : C ∈ classes then Classical.choose (hcls_nonempty C hC) else ⟨0, hkpos⟩
      have hrep_mem : ∀ C ∈ classes, rep C ∈ C := fun C hC => by
        dsimp only [rep]; rw [dif_pos hC]; exact Classical.choose_spec (hcls_nonempty C hC)
      let outLinks : Finset (Fin k) → Finset (Finset (Fin k)) := fun C => classes.filter (fun D => (C, D) ∈ links)
      let Nof : Finset (Fin k) → Finset (Fin k) := fun C => C ∪ (outLinks C).image rep
      let uof : Finset (Fin k) → ℕ := fun C =>
        if hC : C ∈ classes then
          Classical.choose (hint (rep C))
        else 0
      have huof_eq : ∀ C ∈ classes, (uof C : ℚ) = C.sum h := by
        intro C hC
        have hspec := Classical.choose_spec (hint (rep C))
        have hcl : cls (rep C) = C := hcls_of_mem C hC (rep C) (hrep_mem C hC)
        dsimp only [uof]; rw [dif_pos hC, ← hcl]
        convert hspec

      let eP := P.equivFin
      let N : Fin l → Finset (Fin k) := fun a =>
        if ha : a.val < P.card then Nof (eP.symm ⟨a.val, ha⟩).val else ∅
      let u : Fin l → ℕ := fun a =>
        if ha : a.val < P.card then uof (eP.symm ⟨a.val, ha⟩).val else 0

      have hNof_card : ∀ C ∈ P, (Nof C).card = C.card + (outLinks C).card := by
        intro C hCP
        have hC := hP_sub hCP
        have hdisj : Disjoint C ((outLinks C).image rep) := by
          rw [Finset.disjoint_left]
          intro i hiC hiImg
          obtain ⟨D, hDout, rfl⟩ := Finset.mem_image.mp hiImg
          obtain ⟨hD, hCD⟩ := Finset.mem_filter.mp hDout
          have hlt := (Finset.mem_filter.mp hCD).2.1
          have hEq : C = D := (hcls_of_mem C hC _ hiC).symm.trans (hcls_of_mem D hD _ (hrep_mem D hD))
          exact hltC_irrefl C hC (hEq ▸ hlt)
        have hinj : Set.InjOn rep (outLinks C : Set (Finset (Fin k))) := by
          intro D1 hD1 D2 hD2 hEq
          have h1 := (Finset.mem_filter.mp hD1).1
          have h2 := (Finset.mem_filter.mp hD2).1
          exact (hcls_of_mem D1 h1 _ (hrep_mem D1 h1)).symm.trans
            (hEq ▸ hcls_of_mem D2 h2 _ (hrep_mem D2 h2))
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
      have hsum_P_card : ∑ C ∈ P, C.card = pos.card := by
        have hbi : P.biUnion id = pos := by
          ext i; simp only [P, Finset.mem_biUnion, Finset.mem_image, id_eq]
          constructor
          · rintro ⟨C, ⟨j, hjpos, rfl⟩, hiC⟩
            have hCP : cls j ∈ P := Finset.mem_image_of_mem cls hjpos
            have hi0 := (hpos_cls (cls j) (hP_sub hCP)).mp hCP i hiC
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
          · intro hipos
            exact ⟨cls i, ⟨i, hipos, rfl⟩, hcls_self i⟩
        rw [← hbi, Finset.card_biUnion]
        · rfl
        · intro C1 hC1 C2 hC2 hne
          exact hcls_disj C1 (hP_sub hC1) C2 (hP_sub hC2) hne
      have hsum_links_card : ∑ C ∈ P, (outLinks C).card = links.card := by
        have hbi : P.biUnion (fun C => (outLinks C).image (fun D => (C, D))) = links := by
          ext ⟨C, D⟩
          simp only [Finset.mem_biUnion, Finset.mem_image, outLinks, Finset.mem_filter, Prod.mk.injEq]
          constructor
          · rintro ⟨C', _, D', ⟨_, hCD⟩, rfl, rfl⟩; exact hCD
          · intro hCD
            have hC := (Finset.mem_product.mp (Finset.mem_filter.mp hCD).1).1
            have hD := (Finset.mem_product.mp (Finset.mem_filter.mp hCD).1).2
            have hCP := hltC_src_pos C hC D hD (Finset.mem_filter.mp hCD).2.1
            exact ⟨C, hCP, D, ⟨hD, hCD⟩, rfl, rfl⟩
        rw [← hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun C _ => ?_
          exact (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
        · intro C1 _ C2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro e he1 he2
          obtain ⟨D1, _, rfl⟩ := Finset.mem_image.mp he1
          obtain ⟨D2, _, hEq⟩ := Finset.mem_image.mp he2
          exact hne (Prod.mk.inj hEq).1.symm
      have hsum_N : ∑ a : Fin l, (N a).card = pos.card + links.card := by
        have hsplit : ∑ a : Fin l, (N a).card = ∑ C ∈ P, (Nof C).card := by
          have hfilt : ∑ a : Fin l, (N a).card =
              ∑ a ∈ Finset.univ.filter (fun a : Fin l => a.val < P.card), (N a).card := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro a _ hnot
            have hge : ¬ a.val < P.card := by simpa using hnot
            simp [N, hge]
          rw [hfilt]
          refine Finset.sum_bij (fun a ha => (eP.symm ⟨a.val, (Finset.mem_filter.mp ha).2⟩).val)
            ?_ ?_ ?_ ?_
          · intro a ha; exact (eP.symm ⟨a.val, (Finset.mem_filter.mp ha).2⟩).property
          · intro a1 ha1 a2 ha2 hEq
            have h1 : (eP.symm ⟨a1.val, (Finset.mem_filter.mp ha1).2⟩ : {C // C ∈ P}) =
                eP.symm ⟨a2.val, (Finset.mem_filter.mp ha2).2⟩ := Subtype.ext hEq
            have h2 : (⟨a1.val, (Finset.mem_filter.mp ha1).2⟩ : Fin P.card) =
                ⟨a2.val, (Finset.mem_filter.mp ha2).2⟩ := eP.symm.injective h1
            exact Fin.ext (congrArg (fun z : Fin P.card => z.val) h2)
          · intro C hC
            let idx : Fin P.card := eP ⟨C, hC⟩
            refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hl⟩, by simp [idx.isLt], ?_⟩
            simpa [idx] using congrArg Subtype.val (eP.symm_apply_apply ⟨C, hC⟩)
          · intro a ha
            have hlt : a.val < P.card := (Finset.mem_filter.mp ha).2
            simp [N, hlt]
        rw [hsplit]
        calc ∑ C ∈ P, (Nof C).card
            = ∑ C ∈ P, (C.card + (outLinks C).card) := Finset.sum_congr rfl hNof_card
          _ = (∑ C ∈ P, C.card) + (∑ C ∈ P, (outLinks C).card) := Finset.sum_add_distrib
          _ = pos.card + links.card := by rw [hsum_P_card, hsum_links_card]
      refine ⟨N, u, by rw [hsum_N]; exact hE, ?_⟩

      have hΔ_expr : ∀ X : Finset (Fin k),
          ((((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) -
            ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), h i) =
          ∑ C ∈ P, (if ¬ Nof C ⊆ X then (C ∩ X).sum h else 0) := by
        intro X
        have hu_sum : ((((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ)) =
            ∑ C ∈ P, if ¬ Nof C ⊆ X then C.sum h else 0 := by
          have h1 : (Finset.univ.filter (fun a : Fin l => ¬ N a ⊆ X)).sum u =
              ∑ a ∈ Finset.univ.filter (fun a : Fin l => a.val < P.card),
                if ¬ N a ⊆ X then u a else 0 := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a.val < P.card
            · rw [if_pos ha]
            · rw [if_neg ha]; simp [N, ha]
          rw [h1, Nat.cast_sum]
          refine Finset.sum_bij (fun a ha => (eP.symm ⟨a.val, (Finset.mem_filter.mp ha).2⟩).val)
            ?_ ?_ ?_ ?_
          · intro a ha; exact (eP.symm ⟨a.val, (Finset.mem_filter.mp ha).2⟩).property
          · intro a1 ha1 a2 ha2 hEq
            have h1 : (eP.symm ⟨a1.val, (Finset.mem_filter.mp ha1).2⟩ : {C // C ∈ P}) =
                eP.symm ⟨a2.val, (Finset.mem_filter.mp ha2).2⟩ := Subtype.ext hEq
            have h2 : (⟨a1.val, (Finset.mem_filter.mp ha1).2⟩ : Fin P.card) =
                ⟨a2.val, (Finset.mem_filter.mp ha2).2⟩ := eP.symm.injective h1
            exact Fin.ext (congrArg (fun z : Fin P.card => z.val) h2)
          · intro C hC
            let idx : Fin P.card := eP ⟨C, hC⟩
            refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hl⟩, by simp [idx.isLt], ?_⟩
            simpa [idx] using congrArg Subtype.val (eP.symm_apply_apply ⟨C, hC⟩)
          · intro a ha
            have hlt : a.val < P.card := (Finset.mem_filter.mp ha).2
            let C := (eP.symm ⟨a.val, hlt⟩).val
            have hCP : C ∈ P := (eP.symm ⟨a.val, hlt⟩).property
            change ((if ¬ N a ⊆ X then u a else 0 : ℕ) : ℚ) = if ¬ Nof C ⊆ X then C.sum h else 0
            have hNa : N a = Nof C := by simp [N, C, hlt]
            have hua : u a = uof C := by simp [u, C, hlt]
            rw [hNa, hua]
            by_cases hsub : ¬ Nof C ⊆ X
            · rw [if_pos hsub, if_pos hsub]; exact huof_eq C (hP_sub hCP)
            · rw [if_neg hsub, if_neg hsub, Nat.cast_zero]
        have hh_sum : (∑ i ∈ Finset.univ.filter (fun i => i ∉ X), h i) =
            ∑ C ∈ P, (C \ X).sum h := by
          have hzero_drop : (∑ i ∈ Finset.univ.filter (fun i => i ∉ X), h i) =
              ∑ i ∈ pos \ X, h i := by
            symm
            apply Finset.sum_subset
            · intro i hi; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hi.2
            · intro i hi hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, pos] at hnot
              have hle : h i ≤ 0 := by
                by_contra hc; exact hnot ⟨lt_of_not_ge hc, hi⟩
              linarith [hh0 i]
          rw [hzero_drop]
          have hbi : P.biUnion (fun C => C \ X) = pos \ X := by
            ext i; simp only [Finset.mem_biUnion, Finset.mem_sdiff]
            constructor
            · rintro ⟨C, hCP, hiC, hiX⟩
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hpos_cls C (hP_sub hCP)).mp hCP i hiC⟩, hiX⟩
            · rintro ⟨hipos, hiX⟩
              exact ⟨cls i, Finset.mem_image_of_mem cls hipos, hcls_self i, hiX⟩
          rw [← hbi, Finset.sum_biUnion]
          intro C1 hC1 C2 hC2 hne
          exact (hcls_disj C1 (hP_sub hC1) C2 (hP_sub hC2) hne).mono Finset.sdiff_subset Finset.sdiff_subset
        rw [hu_sum, hh_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun C _ => ?_
        by_cases hsub : ¬ Nof C ⊆ X
        · rw [if_pos hsub, if_pos hsub]
          have hpart : (C ∩ X).sum h + (C \ X).sum h = C.sum h := by
            rw [add_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
          linarith
        · rw [if_neg hsub, if_neg hsub]
          push_neg at hsub
          have hCX : C \ X = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_union_left.trans hsub)
          simp [hCX]
      have hΔ_nonneg : ∀ X : Finset (Fin k),
          0 ≤ ((((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) -
            ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), h i) := by
        intro X
        rw [hΔ_expr X]
        refine Finset.sum_nonneg fun C _ => ?_
        by_cases hsub : ¬ Nof C ⊆ X
        · rw [if_pos hsub]; exact Finset.sum_nonneg fun i _ => hh0 i
        · rw [if_neg hsub]
      have hΔ_zero_iff : ∀ X : Finset (Fin k),
          (((((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) -
            ∑ i ∈ Finset.univ.filter (fun i => i ∉ X), h i) = 0) ↔
          (∀ i j, R i j → i ∈ X → j ∈ X) := by
        intro X
        rw [hΔ_expr X]
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun C _ => by
          by_cases hsub : ¬ Nof C ⊆ X
          · rw [if_pos hsub]; exact Finset.sum_nonneg fun i _ => hh0 i
          · rw [if_neg hsub])]
        constructor
        · intro hall i j hij hiX
          by_cases hji : R j i
          · by_cases heq : i = j
            · exact heq ▸ hiX
            · have hi_pos : 0 < h i := by
                have hne : h i ≠ 0 := fun h0 => heq (hhz i h0 j hij)
                exact lt_of_le_of_ne (hh0 i) hne.symm
              have hCP : cls i ∈ P := Finset.mem_image_of_mem cls (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩)
              have hC0 := hall (cls i) hCP
              by_cases hsub : ¬ Nof (cls i) ⊆ X
              · rw [if_pos hsub] at hC0
                have hpos_sum : 0 < (cls i ∩ X).sum h := by
                  have h1 := Finset.single_le_sum (f := h) (fun z _ => hh0 z)
                    (Finset.mem_inter.mpr ⟨hcls_self i, hiX⟩)
                  linarith
                linarith
              · push_neg at hsub
                exact hsub (Finset.mem_union_left _ ((hmem_cls i j).mpr ⟨hij, hji⟩))
          ·
            have hlt : ltC (cls i) (cls j) := (hltC_iff i j).mpr ⟨hij, hji⟩
            have hstep : ∀ C ∈ classes, ∀ D ∈ classes, (C, D) ∈ links →
                (C ∩ X).Nonempty → (D ∩ X).Nonempty := by
              intro C hC D hD hCD ⟨x0, hx0⟩
              have hCP := hltC_src_pos C hC D hD (Finset.mem_filter.mp hCD).2.1
              have hC0 := hall C hCP
              have hsub : Nof C ⊆ X := by
                by_contra hn
                rw [if_pos hn] at hC0
                have hx0_pos : 0 < h x0 := (hpos_cls C hC).mp hCP x0 (Finset.mem_inter.mp hx0).1
                have h1 := Finset.single_le_sum (f := h) (fun z _ => hh0 z) hx0
                linarith
              refine ⟨rep D, Finset.mem_inter.mpr ⟨hrep_mem D hD, hsub ?_⟩⟩
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨D, Finset.mem_filter.mpr ⟨hD, hCD⟩, rfl⟩)
            have hDhit := hchain (fun C => (C ∩ X).Nonempty) hstep (cls i)
              (Finset.mem_image_of_mem cls (Finset.mem_univ i)) (cls j)
              (Finset.mem_image_of_mem cls (Finset.mem_univ j)) hlt
              ⟨i, Finset.mem_inter.mpr ⟨hcls_self i, hiX⟩⟩
            obtain ⟨z, hz⟩ := hDhit
            by_cases hjP : cls j ∈ P
            · have hC0 := hall (cls j) hjP
              have hsub : Nof (cls j) ⊆ X := by
                by_contra hn
                rw [if_pos hn] at hC0
                have hz_pos : 0 < h z := (hpos_cls (cls j) (hP_sub hjP)).mp hjP z (Finset.mem_inter.mp hz).1
                have h1 := Finset.single_le_sum (f := h) (fun y _ => hh0 y) hz
                linarith
              exact hsub (Finset.mem_union_left _ (hcls_self j))
            · obtain ⟨w0, hw0, _⟩ := hzero_singleton (cls j) (Finset.mem_image_of_mem cls (Finset.mem_univ j)) hjP
              have hjw : j = w0 := Finset.mem_singleton.mp (hw0 ▸ hcls_self j)
              have hzw : z = w0 := Finset.mem_singleton.mp (hw0 ▸ (Finset.mem_inter.mp hz).1)
              exact (hjw.trans hzw.symm) ▸ (Finset.mem_inter.mp hz).2
        · intro hR_cl C hCP
          by_cases hsub : ¬ Nof C ⊆ X
          · rw [if_pos hsub]
            have hempty : C ∩ X = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi
              obtain ⟨hiC, hiX⟩ := Finset.mem_inter.mp hi
              apply hsub
              intro y hy
              rcases Finset.mem_union.mp hy with hyC | hyImg
              · have hiy : R i y := ((hmem_cls i y).mp (hcls_of_mem C (hP_sub hCP) i hiC ▸ hyC)).1
                exact hR_cl i y hiy hiX
              · obtain ⟨D, hDout, rfl⟩ := Finset.mem_image.mp hyImg
                obtain ⟨hD, hCD⟩ := Finset.mem_filter.mp hDout
                have hlt := (Finset.mem_filter.mp hCD).2.1
                rw [← hcls_of_mem C (hP_sub hCP) i hiC, ← hcls_of_mem D hD (rep D) (hrep_mem D hD)] at hlt
                exact hR_cl i (rep D) ((hltC_iff i (rep D)).mp hlt).1 hiX
            simp [hempty]
          · rw [if_neg hsub]

      intro t X
      have hge : ∀ Y : Finset (Fin k), ((c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i)) ≤
          (((Y.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ Y)).sum u : ℕ) : ℚ) +
            t * ((Y.sum w : ℕ) : ℚ)) := by
        intro Y
        have hsub := price_sub_target (c := c) (x := x) (w := w) (β := β) hsum N u t Y
        have hP := penalty_nonneg (β := β) hw t Y
        have hD := hΔ_nonneg Y
        dsimp only at hsub hP
        linarith
      have heq_iff : ∀ Z : Finset (Fin k),
          ((((Z.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ Z)).sum u : ℕ) : ℚ) +
            t * ((Z.sum w : ℕ) : ℚ)) = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i)) ↔
          ((∀ i, t < β i → i ∈ Z) ∧ (∀ i, β i < t → i ∉ Z) ∧ (∀ i j, R i j → i ∈ Z → j ∈ Z)) := by
        intro Z
        have hsub := price_sub_target (c := c) (x := x) (w := w) (β := β) hsum N u t Z
        have hPnn := penalty_nonneg (β := β) hw t Z
        have hP0 := penalty_eq_zero_iff (β := β) hw t Z
        have hDnn := hΔ_nonneg Z
        have hD0 := hΔ_zero_iff Z
        dsimp only at hsub hPnn hP0
        constructor
        · intro heq
          have h1 : ((((Finset.univ.filter (fun a => ¬ N a ⊆ Z)).sum u : ℕ) : ℚ) -
              ∑ i ∈ Finset.univ.filter (fun i => i ∉ Z), h i) = 0 := by linarith
          have h2 : (∑ i ∈ Z, (w i : ℚ) * max 0 (t - β i)) +
              (∑ i ∈ Finset.univ.filter (fun i => i ∉ Z), (w i : ℚ) * max 0 (β i - t)) = 0 := by linarith
          exact ⟨(hP0.mp h2).1, (hP0.mp h2).2, hD0.mp h1⟩
        · rintro ⟨h1, h2, h3⟩
          have hpz := hP0.mpr ⟨h1, h2⟩
          have hdz := hD0.mpr h3
          linarith
      dsimp only
      constructor
      · constructor
        · intro hmin
          obtain ⟨Y0, hY0⟩ := hmenu_exists t
          have hY0eq := (heq_iff Y0).mpr hY0
          have hle := hmin Y0
          have hXge := hge X
          exact (heq_iff X).mp (by linarith)
        · intro hmenu Y
          rw [(heq_iff X).mpr hmenu]
          exact hge Y
      · exact (heq_iff X).mpr


theorem bridge : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop),
  (∀ i, 0 < w i) → (∀ i, R i i) → (∀ i j z, R i j → R j z → R i z) →
  (∀ i j, R i j → β i = β j) →
  let S := Finset (Fin k)
  let h := fun i => (x i : ℚ) + β i * (w i : ℚ)
  let agrees := fun (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ) =>
    let price := fun (t : ℚ) (X : S) =>
      ((X.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) +
        t * ((X.sum w : ℕ) : ℚ)
    let menu := fun (t : ℚ) (X : S) => (∀ i, t < β i → i ∈ X) ∧
      (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)
    ∀ t X, ((∀ Y, price t X ≤ price t Y) ↔ menu t X) ∧
      (menu t X → price t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t-β i))
  let cls := fun i => Finset.univ.filter (fun j => R i j ∧ R j i)
  let classes := Finset.univ.image cls
  let pos := Finset.univ.filter (fun i => 0 < h i)
  let ltC := fun (C D : S) => ∃ i ∈ C, ∃ j ∈ D, R i j ∧ ¬ R j i
  let links := (classes ×ˢ classes).filter
    (fun e => ltC e.1 e.2 ∧ ¬ ∃ M ∈ classes, ltC e.1 M ∧ ltC M e.2)
  (∀ i, 0 ≤ h i) → (∀ i, h i = 0 → ∀ j, R i j → i = j) →
    (∀ i, ∃ n : ℕ, (n : ℚ) = (cls i).sum h) → (∑ i, h i) = (c : ℚ) →
    ∀ l edgeBudget : ℕ,
      (∃ (N : Fin l → S) (u : Fin l → ℕ),
        (∑ a, (N a).card) ≤ edgeBudget ∧ agrees l N u) ↔
        (pos.image cls).card ≤ l ∧ pos.card + links.card ≤ edgeBudget) := by
  intro k c x w β R hw hR_refl hR_trans hR_β S h agrees cls classes pos ltC links hh0 hhz hint hsum l edgeBudget
  have hmain := main_proof k c x w β R hw hR_refl hR_trans hR_β hh0 hhz
    (fun i => by
      obtain ⟨n, hn⟩ := hint i
      refine ⟨n, ?_⟩
      have hcl : @Finset.filter (Fin k) (fun j => R i j ∧ R j i) (fun j => Classical.propDecidable _) Finset.univ =
          @Finset.filter (Fin k) (fun j => R i j ∧ R j i) _ Finset.univ := by ext j; simp
      simpa only [cls, h, hcl] using hn)
    hsum l edgeBudget
  dsimp only at hmain
  refine Iff.trans ?_ (Iff.trans hmain ?_)
  · refine exists_congr fun N => exists_congr fun u => and_congr Iff.rfl ?_
    refine forall₂_congr fun t X => ?_
    dsimp only [agrees, S]
    convert Iff.rfl
  · have hpos_eq : pos = @Finset.filter (Fin k) (fun i => 0 < h i) _ Finset.univ := by
      ext i; simp [pos]
    have hcls_eq' : cls = fun i => @Finset.filter (Fin k) (fun j => R i j ∧ R j i) _ Finset.univ := by
      funext i; ext j; simp [cls]
    have himg_pos : @Finset.image (Fin k) (Finset (Fin k)) _ cls pos =
        @Finset.image (Fin k) (Finset (Fin k)) (fun a b => Classical.propDecidable (a = b)) cls pos := by
      ext C; simp
    have hclasses_eq : @Finset.image (Fin k) (Finset (Fin k)) _ cls Finset.univ = classes := by
      ext C; simp [classes]
    have hlinks_eq : @Finset.filter (Finset (Fin k) × Finset (Fin k))
        (fun e => ltC e.1 e.2 ∧ ¬ ∃ M ∈ (@Finset.image (Fin k) (Finset (Fin k)) _ cls Finset.univ), ltC e.1 M ∧ ltC M e.2)
        _ ((@Finset.image (Fin k) (Finset (Fin k)) _ cls Finset.univ) ×ˢ (@Finset.image (Fin k) (Finset (Fin k)) _ cls Finset.univ)) = links := by
      ext ⟨C, D⟩; simp [links, hclasses_eq]
    rw [← hpos_eq, ← hcls_eq', himg_pos, hlinks_eq]

end Proof
end PEqualNP.Outside.L_lib_2722

theorem PEqualNP.Outside.L_lib_2722 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop),
  (∀ i, 0 < w i) → (∀ i, R i i) → (∀ i j z, R i j → R j z → R i z) →
  (∀ i j, R i j → β i = β j) →
  let S := Finset (Fin k)
  let h := fun i => (x i : ℚ) + β i * (w i : ℚ)
  let agrees := fun (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ) =>
    let price := fun (t : ℚ) (X : S) =>
      ((X.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) +
        t * ((X.sum w : ℕ) : ℚ)
    let menu := fun (t : ℚ) (X : S) => (∀ i, t < β i → i ∈ X) ∧
      (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)
    ∀ t X, ((∀ Y, price t X ≤ price t Y) ↔ menu t X) ∧
      (menu t X → price t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t-β i))
  let cls := fun i => Finset.univ.filter (fun j => R i j ∧ R j i)
  let classes := Finset.univ.image cls
  let pos := Finset.univ.filter (fun i => 0 < h i)
  let ltC := fun (C D : S) => ∃ i ∈ C, ∃ j ∈ D, R i j ∧ ¬ R j i
  let links := (classes ×ˢ classes).filter
    (fun e => ltC e.1 e.2 ∧ ¬ ∃ M ∈ classes, ltC e.1 M ∧ ltC M e.2)
  (∀ i, 0 ≤ h i) → (∀ i, h i = 0 → ∀ j, R i j → i = j) →
    (∀ i, ∃ n : ℕ, (n : ℚ) = (cls i).sum h) → (∑ i, h i) = (c : ℚ) →
    ∀ l edgeBudget : ℕ,
      (∃ (N : Fin l → S) (u : Fin l → ℕ),
        (∑ a, (N a).card) ≤ edgeBudget ∧ agrees l N u) ↔
        (pos.image cls).card ≤ l ∧ pos.card + links.card ≤ edgeBudget) :=
  PEqualNP.Outside.L_lib_2722.bridge
