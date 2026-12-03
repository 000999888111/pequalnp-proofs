import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7990 : (let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 27).any (fun k => (3 : Nat).testBit a.val && (3 : Nat).testBit ((k / 1) % 3) && (!keep || (a.val != ((k / 1) % 3))) && (b.val != c.val) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3))); ∀ a b c : Fin 3, feasible true a b c = (40106 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (122094 : Nat).testBit (9 * a.val + 3 * b.val + c.val)) := by
  decide +kernel
