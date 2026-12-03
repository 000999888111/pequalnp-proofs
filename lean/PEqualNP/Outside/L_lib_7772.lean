import Mathlib

theorem PEqualNP.Outside.L_lib_7772 :
    let ways := fun (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit ((code / 1) % 3) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([1, 2, 1, 2, 1, 1, 3, 3, 2] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
