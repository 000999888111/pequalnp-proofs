import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7812 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (3 : Nat).testBit ((code / 1) % 3) && (6 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 27) % 3)) && (!keep || (((code / 9) % 3) != ((code / 27) % 3))))).length; ∀ a b : Fin 3, ways true a b = (([3, 6, 9, 3, 5, 8, 2, 5, 7] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([4, 8, 12, 4, 8, 12, 4, 8, 12] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide +kernel
