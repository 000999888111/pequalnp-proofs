import Mathlib

theorem PEqualNP.Outside.L_lib_7752 :
    let ways := fun (a b : Fin 3) => ((List.range 9).filter (fun code => (5 : Nat).testBit b.val && (5 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([2, 0, 0, 1, 0, 1, 0, 0, 2] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
