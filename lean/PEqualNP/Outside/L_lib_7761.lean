import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7761 :
  let ways := fun (a b : Fin 3) => ((List.range 27).filter (fun code => (5 : Nat).testBit b.val && (5 : Nat).testBit ((code / 1) % 3) && (3 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways a b = (([3, 0, 1, 3, 0, 2, 2, 0, 1] : List Nat).getD (3 * a.val + b.val) 0) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel
