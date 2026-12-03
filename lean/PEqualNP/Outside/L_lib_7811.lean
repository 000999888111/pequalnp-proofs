import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7811 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (3 : Nat).testBit b.val && (3 : Nat).testBit ((code / 3) % 3) && (5 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 1) % 3)) && (!keep || (a.val != ((code / 9) % 3))) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([3, 2, 0, 3, 5, 0, 0, 1, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([4, 3, 0, 3, 5, 0, 1, 2, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide +kernel
