import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2452_aux

private lemma exists_cell_of_mem_Icc {m : ℕ} (a : Fin m → ℚ)
    (ha_nn : ∀ i, 0 ≤ a i) (htot : 0 < ∑ i, a i)
    (X : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ ((∑ i, a i : ℚ) : ℝ)) :
    ∃ (i : Fin m) (s : ℝ), 0 < a i ∧ 0 ≤ s ∧ s ≤ 1 ∧
      ((∑ k : Fin m, if k < i then a k else 0 : ℚ) : ℝ) + s * (a i : ℝ) = X := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i => 0 < a i)
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∑ i : Fin m, a i = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hi : i ∉ S := by rw [h]; exact Finset.notMem_empty i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (ha_nn i)
    linarith
  let row : Fin m → ℚ := fun i => ∑ k : Fin m, if k < i then a k else 0
  have hrow_add : ∀ i : Fin m, row i + a i = ∑ k : Fin m, if k ≤ i then a k else 0 := by
    intro i; dsimp [row]
    have h1 : (∑ k : Fin m, if k ≤ i then a k else 0) =
        ∑ k : Fin m, ((if k < i then a k else 0) + (if k = i then a k else 0)) := by
      apply Finset.sum_congr rfl; intro k _
      by_cases hlt : k < i
      · rw [if_pos (le_of_lt hlt), if_pos hlt, if_neg (ne_of_lt hlt), add_zero]
      · by_cases heq : k = i
        · subst heq; rw [if_pos (le_refl _), if_neg (lt_irrefl _), if_pos rfl, zero_add]
        · have hle : ¬ k ≤ i := fun h => heq (le_antisymm h (le_of_not_gt hlt))
          rw [if_neg hle, if_neg hlt, if_neg heq, add_zero]
    rw [h1, Finset.sum_add_distrib]; simp
  let imax := S.max' hS_ne
  have himax_pos : 0 < a imax := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have himax_tot : row imax + a imax = ∑ i, a i := by
    rw [hrow_add]
    apply Finset.sum_congr rfl; intro k _
    by_cases hle : k ≤ imax
    · rw [if_pos hle]
    · rw [if_neg hle]
      have hk_notS : k ∉ S := fun hkS => hle (Finset.le_max' S k hkS)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_notS
      exact (le_antisymm hk_notS (ha_nn k)).symm
  by_cases hXeq : X = ((∑ i, a i : ℚ) : ℝ)
  · refine ⟨imax, 1, himax_pos, by norm_num, by norm_num, ?_⟩
    rw [one_mul, ← Rat.cast_add, himax_tot, hXeq]
  · have hXlt : X < ((∑ i, a i : ℚ) : ℝ) := lt_of_le_of_ne hX1 hXeq
    let T : Finset (Fin m) := S.filter (fun i => X < (row i : ℝ) + (a i : ℝ))
    have hT_ne : T.Nonempty := by
      refine ⟨imax, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS_ne, ?_⟩⟩
      rw [← Rat.cast_add, himax_tot]; exact hXlt
    let i0 := T.min' hT_ne
    have hi0_T : i0 ∈ T := Finset.min'_mem T hT_ne
    have hi0_S : i0 ∈ S := (Finset.mem_filter.mp hi0_T).1
    have hi0_pos : 0 < a i0 := (Finset.mem_filter.mp hi0_S).2
    have hi0_gt : X < (row i0 : ℝ) + (a i0 : ℝ) := (Finset.mem_filter.mp hi0_T).2
    have hi0_row_le : (row i0 : ℝ) ≤ X := by
      let Slt := S.filter (fun k => k < i0)
      by_cases hne : Slt.Nonempty
      · let k0 := Slt.max' hne
        have hk0_mem : k0 ∈ Slt := Finset.max'_mem Slt hne
        have hk0_S : k0 ∈ S := (Finset.mem_filter.mp hk0_mem).1
        have hk0_lt : k0 < i0 := (Finset.mem_filter.mp hk0_mem).2
        have hk0_notT : k0 ∉ T := fun h => not_lt.mpr (Finset.min'_le T k0 h) hk0_lt
        have hk0_le : (row k0 : ℝ) + (a k0 : ℝ) ≤ X := by
          simp only [T, Finset.mem_filter, not_and, not_lt] at hk0_notT
          exact hk0_notT hk0_S
        have hrow_eq : row i0 = row k0 + a k0 := by
          rw [hrow_add]
          apply Finset.sum_congr rfl; intro k _
          by_cases h1 : k ≤ k0
          · rw [if_pos (lt_of_le_of_lt h1 hk0_lt), if_pos h1]
          · rw [if_neg h1]
            by_cases h2 : k < i0
            · rw [if_pos h2]
              have hk_notS : k ∉ S := fun hkS => h1 (Finset.le_max' Slt k (Finset.mem_filter.mpr ⟨hkS, h2⟩))
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_notS
              exact le_antisymm hk_notS (ha_nn k)
            · rw [if_neg h2]
        rw [hrow_eq, Rat.cast_add]; exact hk0_le
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hrow0 : row i0 = 0 := by
          apply Finset.sum_eq_zero; intro k _
          split_ifs with hlt
          · have hk_notS : k ∉ S := fun hkS => by
              have : k ∈ Slt := Finset.mem_filter.mpr ⟨hkS, hlt⟩
              rw [hne] at this; exact Finset.notMem_empty k this
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_notS
            exact le_antisymm hk_notS (ha_nn k)
          · rfl
        rw [hrow0]; simp [hX0]
    have hai0R : (0 : ℝ) < (a i0 : ℝ) := by exact_mod_cast hi0_pos
    refine ⟨i0, (X - (row i0 : ℝ)) / (a i0 : ℝ), hi0_pos, ?_, ?_, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hi0_row_le) (le_of_lt hai0R)
    · rw [div_le_one hai0R]; linarith
    · rw [div_mul_cancel₀ _ (ne_of_gt hai0R)]; ring

private lemma alpha_le_of_pos_le {m : ℕ} (a : Fin m → ℚ) (ha_nn : ∀ i, 0 ≤ a i)
    (i1 i2 : Fin m) (s1 s2 : ℝ) (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1) (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1)
    (hle : ((∑ k : Fin m, if k < i1 then a k else 0 : ℚ) : ℝ) + s1 * (a i1 : ℝ) ≤
           ((∑ k : Fin m, if k < i2 then a k else 0 : ℚ) : ℝ) + s2 * (a i2 : ℝ)) :
    ∀ k : Fin m, 0 < a k →
      (if k < i1 then (1 : ℝ) else if k = i1 then s1 else 0) ≤
      (if k < i2 then (1 : ℝ) else if k = i2 then s2 else 0) := by
  intro k hka
  have hkaR : (0 : ℝ) < (a k : ℝ) := by exact_mod_cast hka
  rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
  · by_cases h1 : k < i1
    · rw [if_pos h1, if_pos (lt_trans h1 hlt)]
    · by_cases h2 : k = i1
      · subst h2; rw [if_neg (lt_irrefl _), if_pos rfl, if_pos hlt]; exact hs11
      · rw [if_neg h1, if_neg h2]; split_ifs <;> linarith
  · by_cases h1 : k < i1
    · simp [h1]
    · by_cases h2 : k = i1
      · subst h2; simp only [lt_irrefl, ite_false, ite_true]
        have hs : s1 * (a k : ℝ) ≤ s2 * (a k : ℝ) := by linarith
        exact le_of_mul_le_mul_right hs hkaR
      · simp [h1, h2]
  · have hsum_diff : ((∑ r : Fin m, if r < i1 then a r else 0 : ℚ) : ℝ) =
        ((∑ r : Fin m, if r < i2 then a r else 0 : ℚ) : ℝ) + (a i2 : ℝ) +
        ((∑ r : Fin m, if i2 < r ∧ r < i1 then a r else 0 : ℚ) : ℝ) := by
      have hq : (∑ r : Fin m, if r < i1 then a r else 0) =
          (∑ r : Fin m, if r < i2 then a r else 0) + a i2 +
          (∑ r : Fin m, if i2 < r ∧ r < i1 then a r else 0) := by
        have hpt : ∀ r : Fin m, (if r < i1 then a r else 0) =
            (if r < i2 then a r else 0) + (if r = i2 then a r else 0) +
            (if i2 < r ∧ r < i1 then a r else 0) := by
          intro r
          rcases lt_trichotomy r i2 with hr | rfl | hr
          · rw [if_pos (lt_trans hr hgt), if_pos hr, if_neg (ne_of_lt hr), if_neg (fun h => not_lt.mpr (le_of_lt hr) h.1)]
            ring
          · rw [if_pos hgt, if_neg (lt_irrefl _), if_pos rfl, if_neg (fun h => lt_irrefl _ h.1)]
            ring
          · by_cases hr1 : r < i1
            · rw [if_pos hr1, if_neg (not_lt.mpr (le_of_lt hr)), if_neg (ne_of_gt hr), if_pos ⟨hr, hr1⟩]; ring
            · rw [if_neg hr1, if_neg (not_lt.mpr (le_of_lt hr)), if_neg (ne_of_gt hr), if_neg (fun h => hr1 h.2)]; ring
        rw [Finset.sum_congr rfl (fun r _ => hpt r), Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
      exact_mod_cast hq
    have hmid_nn : 0 ≤ ((∑ r : Fin m, if i2 < r ∧ r < i1 then a r else 0 : ℚ) : ℝ) := by
      exact_mod_cast Finset.sum_nonneg (fun r _ => by split_ifs; exact ha_nn r; exact le_refl 0)
    have ha1_nn : (0 : ℝ) ≤ (a i1 : ℝ) := by exact_mod_cast ha_nn i1
    have ha2_nn : (0 : ℝ) ≤ (a i2 : ℝ) := by exact_mod_cast ha_nn i2
    have hs1_zero : s1 * (a i1 : ℝ) = 0 := by nlinarith
    have hs2_one : (1 - s2) * (a i2 : ℝ) = 0 := by nlinarith
    have hmid_zero : ((∑ r : Fin m, if i2 < r ∧ r < i1 then a r else 0 : ℚ) : ℝ) = 0 := by nlinarith
    rcases lt_trichotomy k i2 with hk2 | rfl | hk2
    · rw [if_pos (lt_trans hk2 hgt), if_pos hk2]
    · rw [if_pos hgt, if_neg (lt_irrefl _), if_pos rfl]; nlinarith
    · by_cases hk1 : k < i1
      · exfalso
        have hle_sum : a k ≤ ∑ r : Fin m, if i2 < r ∧ r < i1 then a r else 0 := by
          have h1 := Finset.single_le_sum (f := fun r : Fin m => if i2 < r ∧ r < i1 then a r else 0)
            (fun r _ => by split_ifs; exact ha_nn r; exact le_refl 0) (Finset.mem_univ k)
          rw [if_pos ⟨hk2, hk1⟩] at h1; exact h1
        have hle_sumR : (a k : ℝ) ≤ ((∑ r : Fin m, if i2 < r ∧ r < i1 then a r else 0 : ℚ) : ℝ) := by
          exact_mod_cast hle_sum
        linarith
      · by_cases heq1 : k = i1
        · subst heq1
          rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (not_lt.mpr (le_of_lt hgt)), if_neg (ne_of_gt hgt)]
          nlinarith
        · rw [if_neg hk1, if_neg heq1, if_neg (not_lt.mpr (le_of_lt hk2)), if_neg (ne_of_gt hk2)]

private lemma main_2452 :
    ∀ m n : Nat, ∀ w : Fin m → Fin n → ℚ, (∀ i j, 0 ≤ w i j) →
      let a := fun i => ∑ j, w i j
      let b := fun j => ∑ i, w i j
      let total := ∑ i, a i
      0 < total →
      let row := fun (i : Fin m) => ∑ k : Fin m, if k < i then a k else 0
      let col := fun (j : Fin n) => ∑ k : Fin n, if k < j then b k else 0
      let g := fun (i : Fin m) (j : Fin n) => ∑ k : Fin n, if k < j then w i k else 0
      let f := fun (i : Fin m) (j : Fin n) => ∑ k : Fin m, if k < i then w k j else 0
      let d := fun (i : Fin m) (j : Fin n) (s t : ℝ) =>
        ((∑ k : Fin m, if k < i then g k j else 0 : ℚ) : ℝ) +
        s*(g i j : ℝ)+t*(f i j : ℝ)+s*t*(w i j : ℝ)
      let u := fun (i : Fin m) (j : Fin n) (s t : ℝ) =>
        (total : ℝ)-(row i : ℝ)-s*(a i : ℝ)-(col j : ℝ)-t*(b j : ℝ)+d i j s t
      ∃ (i : Fin m) (j : Fin n) (s t : ℚ), 0 < a i ∧ 0 < b j ∧
        0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        row i + a i*s + col j + b j*t = total ∧
        (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 ∨ (0 < w i j ∧
          2*a i*w i j*s = b j*g i j - a i*f i j + (total-row i-col j)*w i j)) ∧
        ∀ (k : Fin m) (l : Fin n) (p q : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
          min (d k l p q) (u k l p q) ≤ min (d i j s t) (u i j s t) := by
  intro m n w hw a b total htot row col g f d u
  have ha_nn : ∀ i, 0 ≤ a i := fun i => Finset.sum_nonneg (fun j _ => hw i j)
  have hb_nn : ∀ j, 0 ≤ b j := fun j => Finset.sum_nonneg (fun i _ => hw i j)
  have htot_b : ∑ j, b j = total := by dsimp [total, a, b]; rw [Finset.sum_comm]
  have htot_b_pos : 0 < ∑ j, b j := by rw [htot_b]; exact htot
  let α : Fin m → ℝ → Fin m → ℝ := fun i s k => if k < i then 1 else if k = i then s else 0
  let β : Fin n → ℝ → Fin n → ℝ := fun j t l => if l < j then 1 else if l = j then t else 0
  have hd_eq : ∀ i j s t, d i j s t = ∑ k : Fin m, ∑ l : Fin n, α i s k * β j t l * (w k l : ℝ) := by
    intro i j s t
    have hinner : ∀ k : Fin m, (∑ l : Fin n, α i s k * β j t l * (w k l : ℝ)) =
        α i s k * ((g k j : ℝ) + t * (w k j : ℝ)) := by
      intro k
      have h1 : (∑ l : Fin n, α i s k * β j t l * (w k l : ℝ)) =
          α i s k * ∑ l : Fin n, β j t l * (w k l : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
      rw [h1]; congr 1
      have h2 : ∀ l : Fin n, β j t l * (w k l : ℝ) =
          (if l < j then (w k l : ℝ) else 0) + (if l = j then t * (w k l : ℝ) else 0) := by
        intro l; dsimp [β]
        by_cases hlt : l < j
        · rw [if_pos hlt, if_pos hlt, if_neg (ne_of_lt hlt)]; ring
        · by_cases heq : l = j
          · subst heq; rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl]; ring
          · rw [if_neg hlt, if_neg heq, if_neg hlt, if_neg heq]; ring
      rw [Finset.sum_congr rfl (fun l _ => h2 l), Finset.sum_add_distrib]
      have hgR : (g k j : ℝ) = ∑ l : Fin n, if l < j then (w k l : ℝ) else 0 := by
        dsimp [g]; push_cast; apply Finset.sum_congr rfl; intro l _; split_ifs <;> simp
      rw [hgR]; simp
    simp_rw [hinner]
    have houter : ∀ k : Fin m, α i s k * ((g k j : ℝ) + t * (w k j : ℝ)) =
        (if k < i then (g k j : ℝ) else 0) + (if k < i then t * (w k j : ℝ) else 0) +
        (if k = i then s * (g k j : ℝ) + s * t * (w k j : ℝ) else 0) := by
      intro k; dsimp [α]
      by_cases hlt : k < i
      · rw [if_pos hlt, if_pos hlt, if_pos hlt, if_neg (ne_of_lt hlt)]; ring
      · by_cases heq : k = i
        · subst heq; rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos rfl]; ring
        · rw [if_neg hlt, if_neg heq, if_neg hlt, if_neg hlt, if_neg heq]; ring
    rw [Finset.sum_congr rfl (fun k _ => houter k), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hD0 : ((∑ k : Fin m, if k < i then g k j else 0 : ℚ) : ℝ) =
        ∑ k : Fin m, if k < i then (g k j : ℝ) else 0 := by
      push_cast; apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
    have hfR : t * (f i j : ℝ) = ∑ k : Fin m, if k < i then t * (w k j : ℝ) else 0 := by
      dsimp [f]; push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
    dsimp [d]; rw [hD0, hfR]; simp; ring
  have hu_eq : ∀ i j s t, u i j s t = ∑ k : Fin m, ∑ l : Fin n, (1 - α i s k) * (1 - β j t l) * (w k l : ℝ) := by
    intro i j s t
    have hpt : ∀ k l, (1 - α i s k) * (1 - β j t l) * (w k l : ℝ) =
        (w k l : ℝ) - α i s k * (w k l : ℝ) - β j t l * (w k l : ℝ) + α i s k * β j t l * (w k l : ℝ) := by
      intro k l; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin m, ∑ l : Fin n, (w k l : ℝ)) = (total : ℝ) := by
      dsimp [total, a]; push_cast; rfl
    have h2 : (∑ k : Fin m, ∑ l : Fin n, α i s k * (w k l : ℝ)) = (row i : ℝ) + s * (a i : ℝ) := by
      have haR : ∀ k : Fin m, (∑ l : Fin n, α i s k * (w k l : ℝ)) = α i s k * (a k : ℝ) := by
        intro k; rw [← Finset.mul_sum]; dsimp [a]; push_cast; rfl
      simp_rw [haR]
      have hsplit : ∀ k : Fin m, α i s k * (a k : ℝ) =
          (if k < i then (a k : ℝ) else 0) + (if k = i then s * (a k : ℝ) else 0) := by
        intro k; dsimp [α]
        by_cases hlt : k < i
        · rw [if_pos hlt, if_pos hlt, if_neg (ne_of_lt hlt)]; ring
        · by_cases heq : k = i
          · subst heq; rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl]; ring
          · rw [if_neg hlt, if_neg heq, if_neg hlt, if_neg heq]; ring
      rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]
      have hrowR : (row i : ℝ) = ∑ k : Fin m, if k < i then (a k : ℝ) else 0 := by
        dsimp [row]; push_cast; apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
      rw [hrowR]; simp
    have h3 : (∑ k : Fin m, ∑ l : Fin n, β j t l * (w k l : ℝ)) = (col j : ℝ) + t * (b j : ℝ) := by
      rw [Finset.sum_comm]
      have hbR : ∀ l : Fin n, (∑ k : Fin m, β j t l * (w k l : ℝ)) = β j t l * (b l : ℝ) := by
        intro l; rw [← Finset.mul_sum]; dsimp [b]; push_cast; rfl
      simp_rw [hbR]
      have hsplit : ∀ l : Fin n, β j t l * (b l : ℝ) =
          (if l < j then (b l : ℝ) else 0) + (if l = j then t * (b l : ℝ) else 0) := by
        intro l; dsimp [β]
        by_cases hlt : l < j
        · rw [if_pos hlt, if_pos hlt, if_neg (ne_of_lt hlt)]; ring
        · by_cases heq : l = j
          · subst heq; rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl]; ring
          · rw [if_neg hlt, if_neg heq, if_neg hlt, if_neg heq]; ring
      rw [Finset.sum_congr rfl (fun l _ => hsplit l), Finset.sum_add_distrib]
      have hcolR : (col j : ℝ) = ∑ l : Fin n, if l < j then (b l : ℝ) else 0 := by
        dsimp [col]; push_cast; apply Finset.sum_congr rfl; intro l _; split_ifs <;> simp
      rw [hcolR]; simp
    dsimp [u]; rw [h1, h2, h3, hd_eq i j s t]; ring
  have hd_mono : ∀ i1 j1 s1 t1 i2 j2 s2 t2,
      0 ≤ s1 → s1 ≤ 1 → 0 ≤ t1 → t1 ≤ 1 → 0 ≤ s2 → s2 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 →
      (row i1 : ℝ) + s1 * (a i1 : ℝ) ≤ (row i2 : ℝ) + s2 * (a i2 : ℝ) →
      (col j1 : ℝ) + t1 * (b j1 : ℝ) ≤ (col j2 : ℝ) + t2 * (b j2 : ℝ) →
      d i1 j1 s1 t1 ≤ d i2 j2 s2 t2 := by
    intro i1 j1 s1 t1 i2 j2 s2 t2 hs10 hs11 ht10 ht11 hs20 hs21 ht20 ht21 hX hY
    rw [hd_eq, hd_eq]
    apply Finset.sum_le_sum; intro k _
    apply Finset.sum_le_sum; intro l _
    by_cases hw0 : w k l = 0
    · simp [hw0]
    · have hwpos : 0 < w k l := lt_of_le_of_ne (hw k l) (Ne.symm hw0)
      have hak : 0 < a k := lt_of_lt_of_le hwpos (Finset.single_le_sum (fun j _ => hw k j) (Finset.mem_univ l))
      have hbl : 0 < b l := lt_of_lt_of_le hwpos (Finset.single_le_sum (fun i _ => hw i l) (Finset.mem_univ k))
      have hα := alpha_le_of_pos_le a ha_nn i1 i2 s1 s2 hs10 hs11 hs20 hs21 hX k hak
      have hβ := alpha_le_of_pos_le b hb_nn j1 j2 t1 t2 ht10 ht11 ht20 ht21 hY l hbl
      have hα1 : 0 ≤ α i1 s1 k := by dsimp [α]; split_ifs <;> linarith
      have hβ1 : 0 ≤ β j1 t1 l := by dsimp [β]; split_ifs <;> linarith
      have hα2 : 0 ≤ α i2 s2 k := by dsimp [α]; split_ifs <;> linarith
      have hβ2 : 0 ≤ β j2 t2 l := by dsimp [β]; split_ifs <;> linarith
      have hwR : (0 : ℝ) ≤ (w k l : ℝ) := by exact_mod_cast hw k l
      exact mul_le_mul_of_nonneg_right (mul_le_mul hα hβ hβ1 hα2) hwR
  have hu_anti : ∀ i1 j1 s1 t1 i2 j2 s2 t2,
      0 ≤ s1 → s1 ≤ 1 → 0 ≤ t1 → t1 ≤ 1 → 0 ≤ s2 → s2 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 →
      (row i1 : ℝ) + s1 * (a i1 : ℝ) ≤ (row i2 : ℝ) + s2 * (a i2 : ℝ) →
      (col j1 : ℝ) + t1 * (b j1 : ℝ) ≤ (col j2 : ℝ) + t2 * (b j2 : ℝ) →
      u i2 j2 s2 t2 ≤ u i1 j1 s1 t1 := by
    intro i1 j1 s1 t1 i2 j2 s2 t2 hs10 hs11 ht10 ht11 hs20 hs21 ht20 ht21 hX hY
    rw [hu_eq, hu_eq]
    apply Finset.sum_le_sum; intro k _
    apply Finset.sum_le_sum; intro l _
    by_cases hw0 : w k l = 0
    · simp [hw0]
    · have hwpos : 0 < w k l := lt_of_le_of_ne (hw k l) (Ne.symm hw0)
      have hak : 0 < a k := lt_of_lt_of_le hwpos (Finset.single_le_sum (fun j _ => hw k j) (Finset.mem_univ l))
      have hbl : 0 < b l := lt_of_lt_of_le hwpos (Finset.single_le_sum (fun i _ => hw i l) (Finset.mem_univ k))
      have hα := alpha_le_of_pos_le a ha_nn i1 i2 s1 s2 hs10 hs11 hs20 hs21 hX k hak
      have hβ := alpha_le_of_pos_le b hb_nn j1 j2 t1 t2 ht10 ht11 ht20 ht21 hY l hbl
      have hα1 : α i1 s1 k ≤ 1 := by dsimp [α]; split_ifs <;> linarith
      have hβ1 : β j1 t1 l ≤ 1 := by dsimp [β]; split_ifs <;> linarith
      have hα2 : α i2 s2 k ≤ 1 := by dsimp [α]; split_ifs <;> linarith
      have hβ2 : β j2 t2 l ≤ 1 := by dsimp [β]; split_ifs <;> linarith
      have hwR : (0 : ℝ) ≤ (w k l : ℝ) := by exact_mod_cast hw k l
      exact mul_le_mul_of_nonneg_right (mul_le_mul (sub_le_sub_left hα 1) (sub_le_sub_left hβ 1) (sub_nonneg.mpr hβ2) (sub_nonneg.mpr hα1)) hwR
  let mkT : Fin m → Fin n → ℚ → ℚ := fun i j s => (total - row i - col j - a i * s) / b j
  let candS : Fin m → Fin n → Finset ℚ := fun i j =>
    {0, 1, (total - row i - col j) / a i, (total - row i - col j - b j) / a i,
      (b j * g i j - a i * f i j + (total - row i - col j) * w i j) / (2 * a i * w i j)}
  let GoodCand : Fin m × Fin n × ℚ × ℚ → Prop := fun c =>
    0 < a c.1 ∧ 0 < b c.2.1 ∧ 0 ≤ c.2.2.1 ∧ c.2.2.1 ≤ 1 ∧ 0 ≤ c.2.2.2 ∧ c.2.2.2 ≤ 1 ∧
    row c.1 + a c.1 * c.2.2.1 + col c.2.1 + b c.2.1 * c.2.2.2 = total ∧
    (c.2.2.1 = 0 ∨ c.2.2.1 = 1 ∨ c.2.2.2 = 0 ∨ c.2.2.2 = 1 ∨ (0 < w c.1 c.2.1 ∧
      2 * a c.1 * w c.1 c.2.1 * c.2.2.1 = b c.2.1 * g c.1 c.2.1 - a c.1 * f c.1 c.2.1 +
        (total - row c.1 - col c.2.1) * w c.1 c.2.1))
  let cellCands : Fin m × Fin n → Finset (Fin m × Fin n × ℚ × ℚ) := fun p =>
    ((candS p.1 p.2).image (fun s => (p.1, p.2, s, mkT p.1 p.2 s))).filter GoodCand
  let Cands : Finset (Fin m × Fin n × ℚ × ℚ) := (Finset.univ : Finset (Fin m × Fin n)).biUnion cellCands
  have hmem_cand : ∀ (i : Fin m) (j : Fin n) (s : ℚ),
      0 < a i → 0 < b j → s ∈ candS i j → 0 ≤ s → s ≤ 1 → 0 ≤ mkT i j s → mkT i j s ≤ 1 →
      (s = 0 ∨ s = 1 ∨ mkT i j s = 0 ∨ mkT i j s = 1 ∨ (0 < w i j ∧
        2 * a i * w i j * s = b j * g i j - a i * f i j + (total - row i - col j) * w i j)) →
      (i, j, s, mkT i j s) ∈ Cands := by
    intro i j s hai hbj hs_in hs0 hs1 ht0 ht1 hcond
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s, hs_in, rfl⟩, ?_⟩
    have hbal : row i + a i * s + col j + b j * mkT i j s = total := by
      dsimp [mkT]; rw [mul_div_cancel₀ _ (ne_of_gt hbj)]; ring
    exact ⟨hai, hbj, hs0, hs1, ht0, ht1, hbal, hcond⟩
  have hdiag_le : ∀ (i : Fin m) (j : Fin n) (s t : ℝ),
      0 < a i → 0 < b j → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (row i : ℝ) + s * (a i : ℝ) + (col j : ℝ) + t * (b j : ℝ) = (total : ℝ) →
      ∃ c ∈ Cands, d i j s t ≤ d c.1 c.2.1 (c.2.2.1 : ℝ) (c.2.2.2 : ℝ) := by
    intro i j s t hai hbj hs0 hs1 ht0 ht1 hbal
    have haiR : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast hai
    have hbjR : (0 : ℝ) < (b j : ℝ) := by exact_mod_cast hbj
    let s1 : ℚ := (total - row i - col j - b j) / a i
    let s2 : ℚ := (total - row i - col j) / a i
    let slo : ℚ := max 0 s1
    let shi : ℚ := min 1 s2
    have hs_ge_lo : (slo : ℝ) ≤ s := by
      dsimp [slo, s1]; push_cast
      rw [max_le_iff]; refine ⟨hs0, ?_⟩
      rw [div_le_iff₀ haiR]; nlinarith
    have hs_le_hi : s ≤ (shi : ℝ) := by
      dsimp [shi, s2]; push_cast
      rw [le_min_iff]; refine ⟨hs1, ?_⟩
      rw [le_div_iff₀ haiR]; nlinarith
    have hlo_le_hi : slo ≤ shi := by
      have : (slo : ℝ) ≤ (shi : ℝ) := le_trans hs_ge_lo hs_le_hi
      exact_mod_cast this
    have hlo_in : (i, j, slo, mkT i j slo) ∈ Cands := by
      apply hmem_cand i j slo hai hbj
      · rcases le_total (0 : ℚ) s1 with h | h
        · rw [show slo = s1 from max_eq_right h]; simp [candS, s1]
        · rw [show slo = 0 from max_eq_left h]; simp [candS]
      · exact le_max_left 0 s1
      · exact le_trans hlo_le_hi (min_le_left 1 s2)
      · dsimp [mkT]
        have h1 : slo ≤ s2 := le_trans hlo_le_hi (min_le_right 1 s2)
        have h2 : a i * slo ≤ total - row i - col j := by
          have := (le_div_iff₀ hai).mp h1; linarith
        exact div_nonneg (by linarith) (le_of_lt hbj)
      · dsimp [mkT]
        have h1 : s1 ≤ slo := le_max_right 0 s1
        have h2 : total - row i - col j - b j ≤ a i * slo := by
          have := (div_le_iff₀ hai).mp h1; linarith
        rw [div_le_one hbj]; linarith
      · rcases le_total (0 : ℚ) s1 with h | h
        · right; right; right; left
          rw [show slo = s1 from max_eq_right h]; dsimp [mkT, s1]
          rw [mul_div_cancel₀ _ (ne_of_gt hai)]
          have : total - row i - col j - (total - row i - col j - b j) = b j := by ring
          rw [this, div_self (ne_of_gt hbj)]
        · left; exact max_eq_left h
    have hhi_in : (i, j, shi, mkT i j shi) ∈ Cands := by
      apply hmem_cand i j shi hai hbj
      · rcases le_total (1 : ℚ) s2 with h | h
        · rw [show shi = 1 from min_eq_left h]; simp [candS]
        · rw [show shi = s2 from min_eq_right h]; simp [candS, s2]
      · exact le_trans (le_max_left 0 s1) hlo_le_hi
      · exact min_le_left 1 s2
      · dsimp [mkT]
        have h1 : shi ≤ s2 := min_le_right 1 s2
        have h2 : a i * shi ≤ total - row i - col j := by
          have := (le_div_iff₀ hai).mp h1; linarith
        exact div_nonneg (by linarith) (le_of_lt hbj)
      · dsimp [mkT]
        have h1 : s1 ≤ shi := le_trans (le_max_right 0 s1) hlo_le_hi
        have h2 : total - row i - col j - b j ≤ a i * shi := by
          have := (div_le_iff₀ hai).mp h1; linarith
        rw [div_le_one hbj]; linarith
      · rcases le_total (1 : ℚ) s2 with h | h
        · right; left; exact min_eq_left h
        · right; right; left
          rw [show shi = s2 from min_eq_right h]; dsimp [mkT, s2]
          rw [mul_div_cancel₀ _ (ne_of_gt hai)]
          have : total - row i - col j - (total - row i - col j) = 0 := by ring
          rw [this, zero_div]
    let Q : ℝ → ℝ := fun x => d i j x (((total : ℝ) - (row i : ℝ) - (col j : ℝ) - (a i : ℝ) * x) / (b j : ℝ))
    have ht_eq : t = ((total : ℝ) - (row i : ℝ) - (col j : ℝ) - (a i : ℝ) * s) / (b j : ℝ) := by
      rw [eq_div_iff (ne_of_gt hbjR)]; linarith
    have hQ_s : d i j s t = Q s := by rw [ht_eq]
    have hQ_rat : ∀ r : ℚ, d i j (r : ℝ) ((mkT i j r : ℚ) : ℝ) = Q (r : ℝ) := by
      intro r; dsimp [Q, mkT]; push_cast; rfl
    by_cases hw0 : w i j = 0
    · have hQ_lin : ∀ x y : ℝ, Q x - Q y = ((b j : ℝ) * (g i j : ℝ) - (a i : ℝ) * (f i j : ℝ)) / (b j : ℝ) * (x - y) := by
        intro x y; dsimp [Q, d]; rw [hw0]; push_cast; field_simp [ne_of_gt hbjR]; ring
      by_cases hslope : 0 ≤ (b j : ℝ) * (g i j : ℝ) - (a i : ℝ) * (f i j : ℝ)
      · refine ⟨(i, j, shi, mkT i j shi), hhi_in, ?_⟩
        rw [hQ_s, hQ_rat]
        have hd1 := hQ_lin (shi : ℝ) s
        have hnn : 0 ≤ ((b j : ℝ) * (g i j : ℝ) - (a i : ℝ) * (f i j : ℝ)) / (b j : ℝ) :=
          div_nonneg hslope (le_of_lt hbjR)
        nlinarith only [hd1, hnn, hs_le_hi]
      · refine ⟨(i, j, slo, mkT i j slo), hlo_in, ?_⟩
        rw [hQ_s, hQ_rat]
        have hd1 := hQ_lin s (slo : ℝ)
        have hnp : ((b j : ℝ) * (g i j : ℝ) - (a i : ℝ) * (f i j : ℝ)) / (b j : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hslope) (le_of_lt hbjR)
        nlinarith only [hd1, hnp, hs_ge_lo]
    · have hwpos : 0 < w i j := lt_of_le_of_ne (hw i j) (Ne.symm hw0)
      have hwR : (0 : ℝ) < (w i j : ℝ) := by exact_mod_cast hwpos
      let sstar : ℚ := (b j * g i j - a i * f i j + (total - row i - col j) * w i j) / (2 * a i * w i j)
      have hQ_quad : ∀ x y : ℝ, Q x - Q y =
          -((a i : ℝ) * (w i j : ℝ) / (b j : ℝ)) * ((x - (sstar : ℝ)) ^ 2 - (y - (sstar : ℝ)) ^ 2) := by
        intro x y; dsimp [Q, d, sstar]; push_cast
        have h2aw : (2 : ℝ) * (a i : ℝ) * (w i j : ℝ) ≠ 0 := by positivity
        field_simp [ne_of_gt hbjR, h2aw]; ring
      have hc_pos : 0 < (a i : ℝ) * (w i j : ℝ) / (b j : ℝ) := by positivity
      by_cases h1 : sstar < slo
      · refine ⟨(i, j, slo, mkT i j slo), hlo_in, ?_⟩
        rw [hQ_s, hQ_rat]
        have h1R : (sstar : ℝ) < (slo : ℝ) := by exact_mod_cast h1
        have hsq : ((slo : ℝ) - (sstar : ℝ)) ^ 2 ≤ (s - (sstar : ℝ)) ^ 2 := by nlinarith only [h1R, hs_ge_lo]
        have hd1 := hQ_quad s (slo : ℝ)
        nlinarith only [hd1, hsq, hc_pos]
      · by_cases h2 : shi < sstar
        · refine ⟨(i, j, shi, mkT i j shi), hhi_in, ?_⟩
          rw [hQ_s, hQ_rat]
          have h2R : (shi : ℝ) < (sstar : ℝ) := by exact_mod_cast h2
          have hsq : ((shi : ℝ) - (sstar : ℝ)) ^ 2 ≤ (s - (sstar : ℝ)) ^ 2 := by nlinarith only [h2R, hs_le_hi]
          have hd1 := hQ_quad s (shi : ℝ)
          nlinarith only [hd1, hsq, hc_pos]
        · have hlo_le : slo ≤ sstar := le_of_not_gt h1
          have hle_hi : sstar ≤ shi := le_of_not_gt h2
          have hstar_in : (i, j, sstar, mkT i j sstar) ∈ Cands := by
            apply hmem_cand i j sstar hai hbj
            · simp [candS, sstar]
            · exact le_trans (le_max_left 0 s1) hlo_le
            · exact le_trans hle_hi (min_le_left 1 s2)
            · dsimp [mkT]
              have hs2 : sstar ≤ s2 := le_trans hle_hi (min_le_right 1 s2)
              have hmul : a i * sstar ≤ total - row i - col j := by
                have := (le_div_iff₀ hai).mp hs2; linarith
              exact div_nonneg (by linarith) (le_of_lt hbj)
            · dsimp [mkT]
              have hs1' : s1 ≤ sstar := le_trans (le_max_right 0 s1) hlo_le
              have hmul : total - row i - col j - b j ≤ a i * sstar := by
                have := (div_le_iff₀ hai).mp hs1'; linarith
              rw [div_le_one hbj]; linarith
            · right; right; right; right
              refine ⟨hwpos, ?_⟩
              dsimp [sstar]
              have hden : 2 * a i * w i j ≠ 0 := by positivity
              rw [mul_div_cancel₀ _ hden]
          refine ⟨(i, j, sstar, mkT i j sstar), hstar_in, ?_⟩
          rw [hQ_s, hQ_rat]
          have hd1 := hQ_quad s (sstar : ℝ)
          have hsq : 0 ≤ (s - (sstar : ℝ)) ^ 2 := sq_nonneg _
          nlinarith only [hd1, hsq, hc_pos]
  have hCands_ne : Cands.Nonempty := by
    obtain ⟨i, s, hai, hs0, hs1, hX⟩ := exists_cell_of_mem_Icc a ha_nn htot (total : ℝ) (by exact_mod_cast le_of_lt htot) (le_refl _)
    obtain ⟨j, t, hbj, ht0, ht1, hY⟩ := exists_cell_of_mem_Icc b hb_nn htot_b_pos 0 (le_refl 0) (by rw [htot_b]; exact_mod_cast le_of_lt htot)
    have hbal : (row i : ℝ) + s * (a i : ℝ) + (col j : ℝ) + t * (b j : ℝ) = (total : ℝ) := by
      dsimp [row, col]; linarith
    obtain ⟨c, hc, _⟩ := hdiag_le i j s t hai hbj hs0 hs1 ht0 ht1 hbal
    exact ⟨c, hc⟩
  let valC : Fin m × Fin n × ℚ × ℚ → ℝ := fun c => d c.1 c.2.1 (c.2.2.1 : ℝ) (c.2.2.2 : ℝ)
  obtain ⟨cstar, hcstar_mem, hcstar_max⟩ := Finset.exists_max_image Cands valC hCands_ne
  obtain ⟨⟨i0, j0⟩, _, hcstar_cell⟩ := Finset.mem_biUnion.mp hcstar_mem
  have hgood := (Finset.mem_filter.mp hcstar_cell).2
  rcases cstar with ⟨i, j, s, t⟩
  dsimp only [GoodCand] at hgood
  obtain ⟨hai, hbj, hs0, hs1, ht0, ht1, hbal, hcond⟩ := hgood
  have hdu_eq : u i j (s : ℝ) (t : ℝ) = d i j (s : ℝ) (t : ℝ) := by
    dsimp [u]
    have hbalR : (row i : ℝ) + (a i : ℝ) * (s : ℝ) + (col j : ℝ) + (b j : ℝ) * (t : ℝ) = (total : ℝ) := by
      exact_mod_cast hbal
    linarith
  refine ⟨i, j, s, t, hai, hbj, hs0, hs1, ht0, ht1, hbal, hcond, ?_⟩
  intro k l p q hp0 hp1 hq0 hq1
  rw [hdu_eq, min_self]
  let X : ℝ := (row k : ℝ) + p * (a k : ℝ)
  let Y : ℝ := (col l : ℝ) + q * (b l : ℝ)
  have hrow_bounds : ∀ r : Fin m, 0 ≤ row r ∧ row r + a r ≤ total := by
    intro r; constructor
    · exact Finset.sum_nonneg (fun x _ => by split_ifs; exact ha_nn x; exact le_refl 0)
    · have h1 : row r + a r = ∑ x : Fin m, if x ≤ r then a x else 0 := by
        dsimp [row]
        have hpt : ∀ x : Fin m, (if x ≤ r then a x else 0) = (if x < r then a x else 0) + (if x = r then a x else 0) := by
          intro x; rcases lt_trichotomy x r with h | rfl | h
          · rw [if_pos (le_of_lt h), if_pos h, if_neg (ne_of_lt h), add_zero]
          · rw [if_pos (le_refl _), if_neg (lt_irrefl _), if_pos rfl, zero_add]
          · rw [if_neg (not_le.mpr h), if_neg (not_lt.mpr (le_of_lt h)), if_neg (ne_of_gt h), add_zero]
        rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib]; simp
      rw [h1]; apply Finset.sum_le_sum; intro x _; split_ifs; exact le_refl _; exact ha_nn x
  have hcol_bounds : ∀ r : Fin n, 0 ≤ col r ∧ col r + b r ≤ total := by
    intro r; constructor
    · exact Finset.sum_nonneg (fun x _ => by split_ifs; exact hb_nn x; exact le_refl 0)
    · rw [← htot_b]
      have h1 : col r + b r = ∑ x : Fin n, if x ≤ r then b x else 0 := by
        dsimp [col]
        have hpt : ∀ x : Fin n, (if x ≤ r then b x else 0) = (if x < r then b x else 0) + (if x = r then b x else 0) := by
          intro x; rcases lt_trichotomy x r with h | rfl | h
          · rw [if_pos (le_of_lt h), if_pos h, if_neg (ne_of_lt h), add_zero]
          · rw [if_pos (le_refl _), if_neg (lt_irrefl _), if_pos rfl, zero_add]
          · rw [if_neg (not_le.mpr h), if_neg (not_lt.mpr (le_of_lt h)), if_neg (ne_of_gt h), add_zero]
        rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib]; simp
      rw [h1]; apply Finset.sum_le_sum; intro x _; split_ifs; exact le_refl _; exact hb_nn x
  have hX0 : 0 ≤ X := by
    have h1 : (0 : ℝ) ≤ (row k : ℝ) := by exact_mod_cast (hrow_bounds k).1
    have h2 : (0 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast ha_nn k
    dsimp [X]; nlinarith
  have hX1 : X ≤ (total : ℝ) := by
    have h1 : (row k : ℝ) + (a k : ℝ) ≤ (total : ℝ) := by exact_mod_cast (hrow_bounds k).2
    have h2 : (0 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast ha_nn k
    dsimp [X]; nlinarith
  have hY0 : 0 ≤ Y := by
    have h1 : (0 : ℝ) ≤ (col l : ℝ) := by exact_mod_cast (hcol_bounds l).1
    have h2 : (0 : ℝ) ≤ (b l : ℝ) := by exact_mod_cast hb_nn l
    dsimp [Y]; nlinarith
  have hY1 : Y ≤ (total : ℝ) := by
    have h1 : (col l : ℝ) + (b l : ℝ) ≤ (total : ℝ) := by exact_mod_cast (hcol_bounds l).2
    have h2 : (0 : ℝ) ≤ (b l : ℝ) := by exact_mod_cast hb_nn l
    dsimp [Y]; nlinarith
  obtain ⟨i', s', hai', hs'0, hs'1, hX'⟩ := exists_cell_of_mem_Icc a ha_nn htot ((total : ℝ) - Y) (by linarith) (by linarith)
  obtain ⟨j', t', hbj', ht'0, ht'1, hY'⟩ := exists_cell_of_mem_Icc b hb_nn htot_b_pos Y hY0 (by rw [htot_b]; exact hY1)
  have hbal' : (row i' : ℝ) + s' * (a i' : ℝ) + (col j' : ℝ) + t' * (b j' : ℝ) = (total : ℝ) := by
    dsimp [row, col]; linarith
  obtain ⟨c, hc_mem, hle_c⟩ := hdiag_le i' j' s' t' hai' hbj' hs'0 hs'1 ht'0 ht'1 hbal'
  have hc_le_star : valC c ≤ valC (i, j, s, t) := hcstar_max c hc_mem
  have hd'_le : d i' j' s' t' ≤ d i j (s : ℝ) (t : ℝ) := le_trans hle_c hc_le_star
  by_cases hsum : X + Y ≤ (total : ℝ)
  · have hle_d : d k l p q ≤ d i' j' s' t' := by
      apply hd_mono k l p q i' j' s' t' hp0 hp1 hq0 hq1 hs'0 hs'1 ht'0 ht'1
      · dsimp [row, X] at hX' ⊢; linarith
      · dsimp [col, Y] at hY' ⊢; linarith
    exact le_trans (min_le_left _ _) (le_trans hle_d hd'_le)
  · have hdu' : u i' j' s' t' = d i' j' s' t' := by dsimp [u]; linarith
    have hle_u : u k l p q ≤ u i' j' s' t' := by
      apply hu_anti i' j' s' t' k l p q hs'0 hs'1 ht'0 ht'1 hp0 hp1 hq0 hq1
      · dsimp [row, X] at hX' ⊢; linarith
      · dsimp [col, Y] at hY' ⊢; linarith
    exact le_trans (min_le_right _ _) (le_trans hle_u (by rw [hdu']; exact hd'_le))

lemma main_2452_classical : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n : Nat, ∀ w : Fin m → Fin n → ℚ, (∀ i j, 0 ≤ w i j) →
  let a := fun i => ∑ j, w i j
  let b := fun j => ∑ i, w i j
  let total := ∑ i, a i
  0 < total →
  let row := fun (i : Fin m) => ∑ k : Fin m, if k < i then a k else 0
  let col := fun (j : Fin n) => ∑ k : Fin n, if k < j then b k else 0
  let g := fun (i : Fin m) (j : Fin n) => ∑ k : Fin n, if k < j then w i k else 0
  let f := fun (i : Fin m) (j : Fin n) => ∑ k : Fin m, if k < i then w k j else 0
  let d := fun (i : Fin m) (j : Fin n) (s t : ℝ) =>
    ((∑ k : Fin m, if k < i then g k j else 0 : ℚ) : ℝ) +
    s*(g i j : ℝ)+t*(f i j : ℝ)+s*t*(w i j : ℝ)
  let u := fun (i : Fin m) (j : Fin n) (s t : ℝ) =>
    (total : ℝ)-(row i : ℝ)-s*(a i : ℝ)-(col j : ℝ)-t*(b j : ℝ)+d i j s t
  ∃ (i : Fin m) (j : Fin n) (s t : ℚ), 0 < a i ∧ 0 < b j ∧
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    row i + a i*s + col j + b j*t = total ∧
    (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 ∨ (0 < w i j ∧
      2*a i*w i j*s = b j*g i j - a i*f i j + (total-row i-col j)*w i j)) ∧
    ∀ (k : Fin m) (l : Fin n) (p q : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      min (d k l p q) (u k l p q) ≤ min (d i j s t) (u i j s t)) := by
  have hite : ∀ {α : Type} {P : Prop} (d1 d2 : Decidable P) (x y : α),
      @ite α P d1 x y = @ite α P d2 x y := fun d1 d2 _ _ => congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim d1 d2)
  have hite_ltQ : ∀ {n : ℕ} (x y : Fin n) (a : ℚ),
      @ite ℚ (x < y) (Classical.propDecidable _) a 0 = if x < y then a else 0 := fun _ _ _ => hite _ _ _ _
  intro m n w hw
  dsimp only
  intro htot
  have h := main_2452 m n w hw htot
  dsimp only at h ⊢
  simp only [hite_ltQ]
  exact h

end PEqualNP.Outside.L_lib_2452_aux

theorem PEqualNP.Outside.L_lib_2452 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n : Nat, ∀ w : Fin m → Fin n → ℚ, (∀ i j, 0 ≤ w i j) →
  let a := fun i => ∑ j, w i j
  let b := fun j => ∑ i, w i j
  let total := ∑ i, a i
  0 < total →
  let row := fun (i : Fin m) => ∑ k : Fin m, if k < i then a k else 0
  let col := fun (j : Fin n) => ∑ k : Fin n, if k < j then b k else 0
  let g := fun (i : Fin m) (j : Fin n) => ∑ k : Fin n, if k < j then w i k else 0
  let f := fun (i : Fin m) (j : Fin n) => ∑ k : Fin m, if k < i then w k j else 0
  let d := fun (i : Fin m) (j : Fin n) (s t : ℝ) =>
    ((∑ k : Fin m, if k < i then g k j else 0 : ℚ) : ℝ) +
    s*(g i j : ℝ)+t*(f i j : ℝ)+s*t*(w i j : ℝ)
  let u := fun (i : Fin m) (j : Fin n) (s t : ℝ) =>
    (total : ℝ)-(row i : ℝ)-s*(a i : ℝ)-(col j : ℝ)-t*(b j : ℝ)+d i j s t
  ∃ (i : Fin m) (j : Fin n) (s t : ℚ), 0 < a i ∧ 0 < b j ∧
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    row i + a i*s + col j + b j*t = total ∧
    (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 ∨ (0 < w i j ∧
      2*a i*w i j*s = b j*g i j - a i*f i j + (total-row i-col j)*w i j)) ∧
    ∀ (k : Fin m) (l : Fin n) (p q : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      min (d k l p q) (u k l p q) ≤ min (d i j s t) (u i j s t)) :=
  PEqualNP.Outside.L_lib_2452_aux.main_2452_classical
