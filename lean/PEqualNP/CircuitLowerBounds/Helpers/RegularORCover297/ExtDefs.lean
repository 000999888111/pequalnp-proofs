import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Cross

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

def extIdx (t j u : ℕ) : ℕ := d3Val t * u + j / 3

def extFwd (t a x y : ℕ) : Bool :=
  let diff := (y + LVal t - x) % LVal t
  decide (diff < qVal t ∧
    ¬ (a = 0 ∧ diff = 0 ∧ x < hVal t) ∧
    ¬ (a = 1 ∧ diff = 0 ∧ hVal t ≤ x ∧ x < 2 * hVal t) ∧
    ¬ (a = 2 ∧ diff = hVal t ∧ x < hVal t))

lemma extFwd_iff (t a x y : ℕ) :
    extFwd t a x y = true ↔
      (y + LVal t - x) % LVal t < qVal t ∧
      ¬ (a = 0 ∧ (y + LVal t - x) % LVal t = 0 ∧ x < hVal t) ∧
      ¬ (a = 1 ∧ (y + LVal t - x) % LVal t = 0 ∧ hVal t ≤ x ∧ x < 2 * hVal t) ∧
      ¬ (a = 2 ∧ (y + LVal t - x) % LVal t = hVal t ∧ x < hVal t) := by
  exact decide_eq_true_iff

def extAdj (t j1 u1 j2 u2 : ℕ) : Bool :=
  let a1 := j1 % 3
  let a2 := j2 % 3
  if (a1 + 1) % 3 = a2 then extFwd t a1 (extIdx t j1 u1) (extIdx t j2 u2)
  else if (a2 + 1) % 3 = a1 then extFwd t a2 (extIdx t j2 u2) (extIdx t j1 u1)
  else false

lemma extAdj_symm (t j1 u1 j2 u2 : ℕ) : extAdj t j1 u1 j2 u2 = extAdj t j2 u2 j1 u1 := by
  dsimp [extAdj]
  have hno : ¬ ((j1 % 3 + 1) % 3 = j2 % 3 ∧ (j2 % 3 + 1) % 3 = j1 % 3) := by omega
  by_cases h1 : (j1 % 3 + 1) % 3 = j2 % 3
  · have h2 : (j2 % 3 + 1) % 3 ≠ j1 % 3 := fun h => hno ⟨h1, h⟩
    simp only [h1, h2, ↓reduceIte]
  · by_cases h2 : (j2 % 3 + 1) % 3 = j1 % 3
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]

lemma extAdj_irrefl (t j u : ℕ) : extAdj t j u j u = false := by
  dsimp [extAdj]
  have : (j % 3 + 1) % 3 ≠ j % 3 := by omega
  simp only [this, ↓reduceIte]

lemma extIdx_lt {t j u : ℕ} (ht : 1 ≤ t) (hj : j < dVal t) (hu : u < MVal t) :
    extIdx t j u < LVal t := by
  have hd := d_eq_three_d3 ht
  have hj3 : j / 3 < d3Val t := by omega
  dsimp [extIdx, LVal]
  have h1 : d3Val t * u + j / 3 < d3Val t * (u + 1) := by nlinarith
  have h2 : d3Val t * (u + 1) ≤ d3Val t * MVal t := Nat.mul_le_mul_left _ (by omega)
  omega

lemma extIdx_lt_two_h {t j u : ℕ} (ht : 1 ≤ t) (hj : j < dVal t) :
    extIdx t j u < 2 * hVal t ↔ u < rVal t := by
  have hd := d_eq_three_d3 ht
  have hd3 := d3_pos t
  have hj3 : j / 3 < d3Val t := by omega
  rw [two_h_eq, extIdx]
  constructor
  · intro hlt
    by_contra! hge
    have := Nat.mul_le_mul_left (d3Val t) hge
    omega
  · intro hlt
    have hle := Nat.mul_le_mul_left (d3Val t) (show u + 1 ≤ rVal t by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega


end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
