import Mathlib

theorem PEqualNP.Outside.L_lib_7764 :
    let ways := fun (a b : Fin 3) => ((List.range 81).filter (fun code => (3 : Nat).testBit b.val && (5 : Nat).testBit ((code / 3) % 3) && (3 : Nat).testBit ((code / 27) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 27) % 3)) && (((code / 9) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways a b = (([2, 7, 0, 2, 5, 0, 2, 3, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
