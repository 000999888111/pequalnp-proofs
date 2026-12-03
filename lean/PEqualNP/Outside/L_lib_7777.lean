import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7777 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit a.val && (6 : Nat).testBit ((code / 1) % 3) && (3 : Nat).testBit ((code / 3) % 3) && (!keep || (a.val != b.val)) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 2, 3, 1, 0, 2, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([1, 2, 3, 1, 1, 2, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide +kernel
