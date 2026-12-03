import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7793 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (6 : Nat).testBit a.val && (3 : Nat).testBit b.val && (5 : Nat).testBit ((code / 1) % 3) && (6 : Nat).testBit ((code / 3) % 3) && (5 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 1) % 3)) && (!keep || (b.val != ((code / 3) % 3))) && (b.val != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 0, 0, 1, 2, 0, 0, 1, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 0, 0, 1, 6, 0, 0, 2, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide +kernel
