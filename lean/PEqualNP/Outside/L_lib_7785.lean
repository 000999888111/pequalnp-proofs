import Mathlib

theorem PEqualNP.Outside.L_lib_7785 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (6 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 9) % 3)) && (!keep || (b.val != ((code / 3) % 3))) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([6, 5, 5, 3, 3, 2, 3, 2, 3] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([8, 8, 8, 4, 4, 4, 4, 4, 4] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
