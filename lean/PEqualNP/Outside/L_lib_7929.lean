import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7929 : (let feasible := fun (a b c : Fin 3) => (List.range 81).any (fun k => (3 : Nat).testBit c.val && (5 : Nat).testBit ((k / 1) % 3) && (6 : Nat).testBit ((k / 3) % 3) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3))); ∀ a b c : Fin 3, feasible a b c = (38085635 : Nat).testBit (9 * a.val + 3 * b.val + c.val)) := by
  decide +kernel
