import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7814 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (5 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 3) % 3)) && (!keep || (b.val != ((code / 1) % 3))) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([3, 2, 1, 3, 6, 3, 1, 2, 3] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([3, 3, 3, 6, 6, 6, 3, 3, 3] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide +kernel
