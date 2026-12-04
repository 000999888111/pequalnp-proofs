import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14286 :
    let pDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1;
    let eSign : ZMod 3 → ZMod 3 → ℤ := fun a b => if b - a = 1 then (1 : ℤ) else -1;
    ∀ c : Fin 4 → ZMod 3, c 0 ≠ c 1 → c 1 ≠ c 2 → c 2 ≠ c 3 →
    let W : ℤ := eSign (c 0) (c 1) + eSign (c 1) (c 2) + eSign (c 2) (c 3);
    3 * (W * W) = 8 * pDot (c 0) (c 3) + 11 ∧
    (c 0 = c 3 ↔ (W = 3 ∨ W = -3)) ∧
    (c 0 ≠ c 3 ↔ (W = 1 ∨ W = -1)) := by
  decide +kernel
