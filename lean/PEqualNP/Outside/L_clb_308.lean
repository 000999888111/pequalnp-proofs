import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_308 : (
  let bit := fun (i : Fin 8) (j : Nat) => decide (i.val / 2 ^ j % 2 = 1)
  let odd := fun (i : Fin 8) => Bool.xor (Bool.xor (bit i 0) (bit i 1)) (bit i 2)
  let gate := fun (i : Fin 8) => bit i 0 && bit i 1
  let rounded := fun (_i : Fin 8) => false
  let output := fun (i : Fin 8) (z : Bool) => z && bit i 2
  let asQ := fun (z : Bool) => if z = true then (1 : ℚ) else 0
  let gap := fun (f : Fin 8 → ℚ) =>
    Finset.univ.sum (fun i => if odd i = true then f i else -f i) / 4
  (gap (fun i => asQ (rounded i) - asQ (gate i)) = 0) ∧
    (gap (fun i => asQ (output i (rounded i)) - asQ (output i (gate i))) = -1 / 4)
  ) := by
  decide +kernel
