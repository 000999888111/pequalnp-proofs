import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7774 :
  let ways := fun (a b : Fin 3) => ((List.range 81).filter (fun code => (5 : Nat).testBit a.val && (6 : Nat).testBit b.val && (3 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 3) % 3)) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 27) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways a b = (([0, 1, 2, 0, 0, 0, 0, 3, 6] : List Nat).getD (3 * a.val + b.val) 0) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel
