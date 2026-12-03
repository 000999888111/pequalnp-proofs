import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7931 : (let feasible := fun (a b c : Fin 3) => (List.range 9).any (fun k => (3 : Nat).testBit a.val && (5 : Nat).testBit ((k / 1) % 3) && (a.val != ((k / 1) % 3)) && (b.val != c.val) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3))); ∀ a b c : Fin 3, feasible a b c = (122084 : Nat).testBit (9 * a.val + 3 * b.val + c.val)) := by
  decide +kernel
