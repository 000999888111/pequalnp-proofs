import Mathlib

theorem PEqualNP.Outside.L_lib_7768 :
  let ways := fun (a b : Fin 3) => ((List.range 27).filter (fun code => (5 : Nat).testBit a.val && (5 : Nat).testBit b.val && (3 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (b.val != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([2, 0, 1, 0, 0, 0, 1, 0, 4] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways a b
  fin_cases a <;> fin_cases b <;> decide
