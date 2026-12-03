import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_7815 :
  let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (6 : Nat).testBit a.val && (6 : Nat).testBit b.val && (3 : Nat).testBit ((code / 3) % 3) && (5 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (!keep || (((code / 3) % 3) != ((code / 27) % 3))) && (((code / 9) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 0, 0, 0, 2, 3, 0, 4, 4] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 0, 0, 0, 2, 4, 0, 6, 6] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide
