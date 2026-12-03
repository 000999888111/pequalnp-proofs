import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7745 :
    let ways := fun (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit a.val && (a.val != ((code / 1) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([2, 1, 1, 1, 2, 1, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  decide
