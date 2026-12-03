import Mathlib

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7832 :
  let ways := fun (a b c : Fin 3) => ((List.range 81).filter (fun k => (6 : Nat).testBit a.val && (5 : Nat).testBit c.val && (6 : Nat).testBit ((k / 27) % 3) && (a.val != b.val) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways a b c = ([0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,3,1,0,1,1,0,2,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  dsimp only
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
