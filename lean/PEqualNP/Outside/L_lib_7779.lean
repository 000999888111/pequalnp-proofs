import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7779 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 9).filter (fun code => (6 : Nat).testBit b.val && (a.val != b.val) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (!keep || (((code / 1) % 3) != ((code / 3) % 3))))).length; ∀ a b : Fin 3, ways true a b = (([0, 3, 3, 0, 0, 3, 0, 3, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 4, 4, 0, 0, 4, 0, 4, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide +kernel
