import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7566 :
  let N : ℚ → ℚ → ℚ := fun a b => a ^ 2 + 3 * b ^ 2;
  let C : ℚ → ℚ → ℚ := fun a b => a * (a ^ 2 - 9 * b ^ 2);
  N 2 0 = 4 ∧ C 2 0 = 8 ∧
  N (-1) 1 = 4 ∧ C (-1) 1 = 8 ∧
  N (-1) (-1) = 4 ∧ C (-1) (-1) = 8 ∧
  N (-2) 0 = 4 ∧ C (-2) 0 = -8 ∧
  N 1 1 = 4 ∧ C 1 1 = -8 ∧
  N 1 (-1) = 4 ∧ C 1 (-1) = -8 ∧
  N ((2 : ℚ) / 7) ((8 : ℚ) / 7) = 4 ∧
  C ((2 : ℚ) / 7) ((8 : ℚ) / 7) = -(1144 : ℚ) / 343 ∧
  C ((2 : ℚ) / 7) ((8 : ℚ) / 7) < 8 := by
  norm_num
