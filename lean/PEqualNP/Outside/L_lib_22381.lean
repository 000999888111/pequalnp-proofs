import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_22381 : (
  let forbid : Fin 6 → ZMod 3 := fun i =>
    if i.val < 2 then 0 else if i.val < 5 then 1 else 2;
  (∃ c : Fin 6 → ZMod 3,
    (∀ i : Fin 6, c i ≠ c (i + 1)) ∧ (∀ i : Fin 6, c i ≠ forbid i)) ∧
  (∀ c : Fin 6 → ZMod 3,
    (∀ i : Fin 6, c i ≠ c (i + 1)) → (∀ i : Fin 6, c i ≠ forbid i) → c 0 = 2)
  ) := by
  decide +kernel
