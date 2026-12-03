import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_7787 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (6 : Nat).testBit a.val && (5 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (!keep || (((code / 1) % 3) != ((code / 9) % 3))))).length; ∀ a b : Fin 3, ways true a b = (([0, 0, 0, 1, 2, 1, 2, 3, 1] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 0, 0, 2, 4, 2, 2, 4, 2] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  decide
