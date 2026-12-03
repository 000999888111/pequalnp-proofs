import Mathlib

theorem PEqualNP.Outside.L_lib_7809 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (5 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (!keep || (((code / 1) % 3) != ((code / 9) % 3))))).length; ∀ a b : Fin 3, ways true a b = (([1, 3, 1, 2, 2, 2, 1, 3, 1] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([2, 6, 3, 3, 4, 3, 3, 6, 2] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
