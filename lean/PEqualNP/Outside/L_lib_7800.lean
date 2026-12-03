import Mathlib

theorem PEqualNP.Outside.L_lib_7800 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 9).filter (fun code => (5 : Nat).testBit a.val && (a.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (!keep || (((code / 1) % 3) != ((code / 3) % 3))))).length; ∀ a b : Fin 3, ways true a b = (([2, 3, 3, 0, 0, 0, 3, 3, 2] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([4, 4, 4, 0, 0, 0, 4, 4, 4] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
