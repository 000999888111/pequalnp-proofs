import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_20002 : ((∀ k D r : ℤ,
  let q : ℤ := D - r;
  (2 * k - 1) * D * D + 2 * D * r - r * r = 2 * k * D * D - q * q) ∧
(∀ k : ℤ,
  k * k - 4 * (2 * k - 1) = (k - 4) * (k - 4) - 12 ∧
  (1 ≤ k → k ≤ 7 → k * k - 4 * (2 * k - 1) < 0) ∧
  (8 ≤ k → 0 < k * k - 4 * (2 * k - 1))) ∧
((7 : ℤ) * 7 - 4 * (2 * 7 - 1) = -3 ∧ (8 : ℤ) * 8 - 4 * (2 * 8 - 1) = 4) ∧
((2 * 3 * (2 : ℤ) * 2 - 1 * 1) * (2 * 2 + 1 * 1) * (2 * 2 + 1 * 1) = 575 ∧
  (575 : ℤ) < 3 * 3 * (2 * 2) * (2 * 2) * (2 * 2) ∧
  (3 : ℤ) * 3 * (100 * 100) * (100 * 100) * (100 * 100) <
    (2 * 3 * (100 : ℤ) * 100 - 51 * 51) * (100 * 100 + 51 * 51) * (100 * 100 + 51 * 51))) := by
  refine ⟨?_, ?_, ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩
  · intro k D r
    dsimp only
    have h1 : (2 * k - 1) * D * D = 2 * k * D * D - D * D := by
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
    have h2 : (D - r) * (D - r) = D * D - 2 * (D * r) + r * r := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm r D]
      omega
    have h3 : 2 * D * r = 2 * (D * r) := Int.mul_assoc 2 D r
    omega
  · intro k
    have hsq : (k - 4) * (k - 4) = k * k - 8 * k + 16 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm k 4]
      omega
    have hlin : 4 * (2 * k - 1) = 8 * k - 4 := by
      rw [Int.mul_sub]
      omega
    have hid : k * k - 4 * (2 * k - 1) = (k - 4) * (k - 4) - 12 := by omega
    refine ⟨hid, ?_, ?_⟩
    · intro hlo hhi
      have hnn : 0 ≤ (3 - (k - 4)) * (3 + (k - 4)) := Int.mul_nonneg (by omega) (by omega)
      have hexp : (3 - (k - 4)) * (3 + (k - 4)) = 9 - (k - 4) * (k - 4) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (k - 4) 3]
        omega
      omega
    · intro hge
      have hnn : 0 ≤ ((k - 4) - 4) * ((k - 4) + 4) := Int.mul_nonneg (by omega) (by omega)
      have hexp : ((k - 4) - 4) * ((k - 4) + 4) = (k - 4) * (k - 4) - 16 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm 4 (k - 4)]
        omega
      omega
