import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8417 : (let base := fun (a b : Fin 3) => ((List.range 243).filter (fun k => (3 : Nat).testBit a.val && (6 : Nat).testBit b.val && (6 : Nat).testBit ((k / 9) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (5 : Nat).testBit ((k / 81) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)))).length; ∀ a b : Fin 3, base a b = ([0,4,3,0,14,5,0,0,0] : List Nat).getD (3*a.val+b.val) 0) := by
  decide
