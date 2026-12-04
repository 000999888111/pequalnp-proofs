import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14288 :
  let eSign : ZMod 3 → ZMod 3 → ℤ := fun a b => if b - a = 1 then (1 : ℤ) else -1;
  ∀ c : Fin 9 → ZMod 3,
    c 0 ≠ c 1 → c 1 ≠ c 2 →
    c 0 ≠ c 3 → c 3 ≠ c 4 → c 4 ≠ c 5 → c 5 ≠ c 2 →
    c 0 ≠ c 6 → c 6 ≠ c 7 → c 7 ≠ c 8 → c 8 ≠ c 2 →
    let W2 : ℤ := eSign (c 0) (c 1) + eSign (c 1) (c 2);
    let W4a : ℤ := eSign (c 0) (c 3) + eSign (c 3) (c 4) + eSign (c 4) (c 5) + eSign (c 5) (c 2);
    let W4b : ℤ := eSign (c 0) (c 6) + eSign (c 6) (c 7) + eSign (c 7) (c 8) + eSign (c 8) (c 2);
    (c 0 = c 2 ↔ W2 = 0) ∧ (c 0 = c 2 ↔ W4a = 0) ∧ (c 0 = c 2 ↔ W4b = 0) ∧
    (c 0 = c 2 → W4a - W2 = 0 ∧ W4b - W2 = 0 ∧ W4a - W4b = 0) ∧
    ((W4a - W2) * (W4a - W2) = 0 ∨ (W4a - W2) * (W4a - W2) = 36) ∧
    ((W4b - W2) * (W4b - W2) = 0 ∨ (W4b - W2) * (W4b - W2) = 36) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
