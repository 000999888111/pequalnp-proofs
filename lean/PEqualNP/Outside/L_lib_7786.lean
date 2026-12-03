import Mathlib

theorem PEqualNP.Outside.L_lib_7786 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (3 : Nat).testBit a.val && (6 : Nat).testBit b.val && (3 : Nat).testBit ((code / 3) % 3) && (3 : Nat).testBit ((code / 27) % 3) && (a.val != ((code / 9) % 3)) && (a.val != ((code / 27) % 3)) && (!keep || (b.val != ((code / 1) % 3))) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 3, 3, 0, 0, 3, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 4, 4, 0, 0, 4, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
