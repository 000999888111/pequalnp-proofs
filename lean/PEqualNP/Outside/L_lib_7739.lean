import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7739 :
  let ways := fun (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit a.val && (3 : Nat).testBit b.val && (6 : Nat).testBit ((code / 1) % 3) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([2, 1, 0, 3, 1, 0, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel
