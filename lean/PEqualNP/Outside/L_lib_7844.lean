import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_7844 : (let ways := fun (a b c : Fin 3) => ((List.range 81).filter (fun k => (5 : Nat).testBit b.val && (5 : Nat).testBit ((k / 1) % 3) && (3 : Nat).testBit ((k / 9) % 3) && (a.val != b.val) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != c.val) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways a b c = ([0,0,0,0,0,0,0,1,0,0,2,2,0,0,0,2,0,0,0,2,1,0,0,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0) := by
  dsimp only
  decide
