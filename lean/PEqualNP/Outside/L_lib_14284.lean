import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_14284 : (let pDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1;
let eSign : ZMod 3 → ZMod 3 → ℤ := fun a b => if b - a = 1 then (1 : ℤ) else -1;
∀ c : Fin 8 → ZMod 3,
  c 0 ≠ c 1 → c 1 ≠ c 2 → c 2 ≠ c 7 →
  c 0 ≠ c 3 → c 3 ≠ c 4 → c 4 ≠ c 7 →
  c 0 ≠ c 5 → c 5 ≠ c 6 → c 6 ≠ c 7 →
  let Wa : ℤ := eSign (c 0) (c 1) + eSign (c 1) (c 2) + eSign (c 2) (c 7);
  let Wb : ℤ := eSign (c 0) (c 3) + eSign (c 3) (c 4) + eSign (c 4) (c 7);
  let Wc : ℤ := eSign (c 0) (c 5) + eSign (c 5) (c 6) + eSign (c 6) (c 7);
  3 * (Wa * Wa) = 8 * pDot (c 0) (c 7) + 11 ∧
  Wa * Wa = Wb * Wb ∧ Wb * Wb = Wc * Wc ∧
  ((Wa - Wb) * (Wa - Wb) + (Wb - Wc) * (Wb - Wc) + (Wc - Wa) * (Wc - Wa) = 0 ∨
   (Wa - Wb) * (Wa - Wb) + (Wb - Wc) * (Wb - Wc) + (Wc - Wa) * (Wc - Wa) = 72) ∧
  (c 0 ≠ c 7 → Wa = Wb ∧ Wb = Wc) ∧
  ((Wa - Wb ≠ 0 ∨ Wb - Wc ≠ 0 ∨ Wc - Wa ≠ 0) →
    c 0 = c 7 ∧ (Wa - Wb = 0 ∨ Wb - Wc = 0 ∨ Wc - Wa = 0))) := by
  decide +kernel
