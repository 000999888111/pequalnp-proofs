import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_7791 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (3 : Nat).testBit ((code / 1) % 3) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (!keep || (((code / 1) % 3) != ((code / 27) % 3))) && (((code / 9) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([7, 8, 9, 8, 7, 9, 5, 5, 6] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([12, 12, 12, 12, 12, 12, 8, 8, 8] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  decide
