import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7740 : let ways := fun (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit b.val && (6 : Nat).testBit ((code / 1) % 3) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([2, 3, 0, 1, 1, 0, 1, 2, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  set_option synthInstance.maxSize 8192 in
    decide +kernel
