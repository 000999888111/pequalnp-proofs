import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_7833 : (let ways := fun (a b c : Fin 3) => ((List.range 81).filter (fun k => (6 : Nat).testBit ((k / 1) % 3) && (3 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways a b c = ([2,0,2,2,1,1,4,1,3,5,1,4,1,0,1,6,1,5,3,1,2,1,1,0,4,2,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0) := by
  dsimp only
  decide
