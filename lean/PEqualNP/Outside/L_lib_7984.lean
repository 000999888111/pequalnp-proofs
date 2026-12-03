import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7984 : (let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 81).any (fun k => (6 : Nat).testBit b.val && (3 : Nat).testBit ((k / 3) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (!keep || (a.val != ((k / 1) % 3))) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 27) % 3))); ∀ a b c : Fin 3, feasible true a b c = (102969496 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (107164056 : Nat).testBit (9 * a.val + 3 * b.val + c.val)) := by
  decide +kernel
