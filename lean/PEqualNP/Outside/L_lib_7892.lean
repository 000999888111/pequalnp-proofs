import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7892 : (let ways := fun (a b c : Fin 3) => ((List.range 27).filter (fun k => (6 : Nat).testBit b.val && (3 : Nat).testBit ((k / 1) % 3) && (6 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)))).length; ∀ a b c : Fin 3, ways a b c = ([0,0,0,2,2,0,0,0,2,0,0,0,1,1,1,0,0,1,0,0,0,0,0,1,0,0,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0) := by
  decide
