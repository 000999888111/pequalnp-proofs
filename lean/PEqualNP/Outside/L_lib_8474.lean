import Mathlib

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_8474 :
    let base := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (3 : Nat).testBit b.val && (5 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 27) % 3) && (3 : Nat).testBit ((k / 81) % 3) && (6 : Nat).testBit ((k / 243) % 3) && (a.val != ((k / 27) % 3)) && (a.val != ((k / 243) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 243) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 27) % 3) != ((k / 81) % 3)))).length; ∀ a b : Fin 3, base a b = ([16,12,0,6,9,0,2,0,0] : List Nat).getD (3*a.val+b.val) 0 := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
