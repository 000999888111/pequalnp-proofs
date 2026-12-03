import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_8421 : (let base := fun (a b : Fin 3) => ((List.range 243).filter (fun k => (5 : Nat).testBit ((k / 1) % 3) && (6 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 9) % 3) && (3 : Nat).testBit ((k / 81) % 3) && (a.val != ((k / 9) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)))).length; ∀ a b : Fin 3, base a b = ([6,4,1,6,3,2,3,2,0] : List Nat).getD (3*a.val+b.val) 0) := by
  decide +kernel
