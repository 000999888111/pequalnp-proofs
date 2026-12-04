import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14554 :
  let pDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1;
  let eSign : ZMod 3 → ZMod 3 → ℤ := fun a b => if b - a = 1 then (1 : ℤ) else -1;
  ∀ c : Fin 4 → ZMod 3, c 0 ≠ c 1 → c 1 ≠ c 2 → c 2 ≠ c 3 →
    let s0 : ℤ := eSign (c 0) (c 1);
    let s1 : ℤ := eSign (c 1) (c 2);
    let s2 : ℤ := eSign (c 2) (c 3);
    3 * (s0 * s1) + 2 * pDot (c 0) (c 2) = 1 ∧
    3 * (s1 * s2) + 2 * pDot (c 1) (c 3) = 1 ∧
    4 * pDot (c 0) (c 3) = 3 * (s0 * s1 + s1 * s2 + s0 * s2) - 1 ∧
    3 * (s0 * s2) = 4 * pDot (c 0) (c 3) + 2 * pDot (c 0) (c 2) + 2 * pDot (c 1) (c 3) - 1 ∧
    (pDot (c 0) (c 3) = 2 ↔ (s0 = s1 ∧ s1 = s2)) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
