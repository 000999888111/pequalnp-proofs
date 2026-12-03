import Mathlib

theorem PEqualNP.Outside.L_lib_7801 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (3 : Nat).testBit b.val && (6 : Nat).testBit ((code / 1) % 3) && (5 : Nat).testBit ((code / 3) % 3) && (!keep || (a.val != ((code / 3) % 3))) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([1, 0, 0, 3, 1, 0, 2, 1, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([5, 2, 0, 3, 1, 0, 4, 1, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide
