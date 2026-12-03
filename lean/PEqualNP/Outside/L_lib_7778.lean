import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7778 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (6 : Nat).testBit b.val && (6 : Nat).testBit ((code / 1) % 3) && (3 : Nat).testBit ((code / 9) % 3) && (6 : Nat).testBit ((code / 27) % 3) && (a.val != ((code / 3) % 3)) && (a.val != ((code / 27) % 3)) && (!keep || (b.val != ((code / 1) % 3))) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 27) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 1, 1, 0, 0, 1, 0, 2, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 2, 2, 0, 1, 1, 0, 2, 2] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide +kernel
