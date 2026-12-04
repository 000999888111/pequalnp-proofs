import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14697 :
    let pDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1;
    let eSign : ZMod 3 → ZMod 3 → ℤ := fun a b => if b - a = 1 then (1 : ℤ) else -1;
    ∀ c : Fin 5 → ZMod 3, c 0 ≠ c 1 → c 1 ≠ c 2 → c 2 ≠ c 3 → c 3 ≠ c 4 →
      let S4 : ℤ := eSign (c 0) (c 1) + eSign (c 1) (c 2) + eSign (c 2) (c 3) + eSign (c 3) (c 4);
      (c 0 = c 4 ↔ S4 = 0) ∧
      ((S4 = 0 ∧ pDot (c 0) (c 4) = 2) ∨ ((S4 * S4 = 4 ∨ S4 * S4 = 16) ∧ pDot (c 0) (c 4) = -1)) ∧
      4 * (2 - pDot (c 0) (c 4)) ≤ 3 * (S4 * S4) ∧
      3 * (S4 * S4) ≤ 16 * (2 - pDot (c 0) (c 4)) := by
  decide +kernel
