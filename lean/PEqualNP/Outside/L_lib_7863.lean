import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_7863 : let ways := fun (a b c : Fin 3) => ((List.range 81).filter (fun k => (5 : Nat).testBit b.val && (6 : Nat).testBit c.val && (6 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways a b c = ([0,2,2,0,0,0,0,1,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,2,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  intro ways
  decide
