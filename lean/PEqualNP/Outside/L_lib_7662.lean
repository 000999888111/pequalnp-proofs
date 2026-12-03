import Mathlib

namespace PEqualNP.Outside.L_lib_7662

private lemma lower_interval (x : ℚ) (ha : (279 / 1000 : ℚ) ≤ x)
    (hb : x ≤ (7 / 25 : ℚ)) :
    (1 - 3 * x ^ 2) ^ 5 <
      (3 * (1 - x) ^ 5 - 3 * (1 - 2 * x) ^ 5 + (1 - 3 * x) ^ 5) ^ 2 := by
  have h₁ : (1 - (7 / 25 : ℚ)) ^ 5 ≤ (1 - x) ^ 5 := by
    apply pow_le_pow_left₀ <;> linarith
  have h₂ : (1 - 2 * x) ^ 5 ≤ (1 - 2 * (279 / 1000 : ℚ)) ^ 5 := by
    apply pow_le_pow_left₀ <;> linarith
  have h₃ : (1 - 3 * (7 / 25 : ℚ)) ^ 5 ≤ (1 - 3 * x) ^ 5 := by
    apply pow_le_pow_left₀ <;> linarith
  have hz : (529 / 1000 : ℚ) <
      3 * (1 - x) ^ 5 - 3 * (1 - 2 * x) ^ 5 + (1 - 3 * x) ^ 5 := by
    norm_num at h₁ h₂ h₃ ⊢
    linarith only [h₁, h₂, h₃]
  have hx : (279 / 1000 : ℚ) ^ 2 ≤ x ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  have hx' : x ^ 2 ≤ (7 / 25 : ℚ) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  have he : (1 - 3 * x ^ 2) ^ 5 ≤ (1 - 3 * (279 / 1000 : ℚ) ^ 2) ^ 5 := by
    apply pow_le_pow_left₀ <;> (norm_num at hx hx' ⊢; linarith only [hx, hx'])
  calc
    (1 - 3 * x ^ 2) ^ 5 ≤ (1 - 3 * (279 / 1000 : ℚ) ^ 2) ^ 5 := he
    _ < (529 / 1000 : ℚ) ^ 2 := by norm_num
    _ < _ := by apply pow_lt_pow_left₀ <;> first | exact hz | norm_num

private lemma upper_interval (x : ℚ) (ha : (31 / 100 : ℚ) ≤ x)
    (hb : x ≤ (8 / 25 : ℚ)) :
    3 * (1 - x) ^ 6 - 3 * (1 - 2 * x) ^ 6 + (1 - 3 * x) ^ 6 <
      (1 - 3 * x ^ 2) ^ 3 := by
  have h₁ : (1 - x) ^ 6 ≤ (1 - (31 / 100 : ℚ)) ^ 6 := by
    apply pow_le_pow_left₀ <;> linarith
  have h₂ : (1 - 2 * (8 / 25 : ℚ)) ^ 6 ≤ (1 - 2 * x) ^ 6 := by
    apply pow_le_pow_left₀ <;> linarith
  have h₃ : (1 - 3 * x) ^ 6 ≤ (1 - 3 * (31 / 100 : ℚ)) ^ 6 := by
    apply pow_le_pow_left₀ <;> linarith
  have hx : x ^ 2 ≤ (8 / 25 : ℚ) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  calc
    3 * (1 - x) ^ 6 - 3 * (1 - 2 * x) ^ 6 + (1 - 3 * x) ^ 6 < (159 / 500 : ℚ) := by
      norm_num at h₁ h₂ h₃ ⊢
      linarith only [h₁, h₂, h₃]
    _ < (1 - 3 * (8 / 25 : ℚ) ^ 2) ^ 3 := by norm_num
    _ ≤ (1 - 3 * x ^ 2) ^ 3 := by
      apply pow_le_pow_left₀
      · norm_num
      · norm_num at hx ⊢
        linarith only [hx]

end PEqualNP.Outside.L_lib_7662

theorem PEqualNP.Outside.L_lib_7662 :
    let Wc : ℕ → ℚ → ℚ := fun k x => (1 - x) ^ k - 2 * (1 - 2 * x) ^ k + (1 - 3 * x) ^ k;
    let Z : ℕ → ℚ → ℚ := fun k x => 3 * (1 - x) ^ k - 3 * (1 - 2 * x) ^ k + (1 - 3 * x) ^ k;
    let Ze : ℚ → ℚ := fun x => 1 - 3 * x ^ 2;
    ((279 / 1000 : ℚ) * Z 4 (279 / 1000) < Wc 4 (279 / 1000)) ∧
    (Wc 4 (7 / 25) < (7 / 25 : ℚ) * Z 4 (7 / 25)) ∧
    (∀ x : ℚ, (279 / 1000 : ℚ) ≤ x → x ≤ (7 / 25 : ℚ) → Ze x ^ 5 < Z 5 x ^ 2) ∧
    ((31 / 100 : ℚ) * Z 5 (31 / 100) < Wc 5 (31 / 100)) ∧
    (Wc 5 (8 / 25) < (8 / 25 : ℚ) * Z 5 (8 / 25)) ∧
    (∀ x : ℚ, (31 / 100 : ℚ) ≤ x → x ≤ (8 / 25 : ℚ) → Z 6 x < Ze x ^ 3) := by
  dsimp only
  exact ⟨by norm_num, by norm_num, PEqualNP.Outside.L_lib_7662.lower_interval,
    by norm_num, by norm_num, PEqualNP.Outside.L_lib_7662.upper_interval⟩
