import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7727 : let ways := fun (a b : Fin 3) => ((List.range 27).filter (fun code => (6 : Nat).testBit a.val && (3 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways a b = (([0, 0, 0, 4, 5, 3, 3, 3, 2] : List Nat).getD (3 * a.val + b.val) 0) := by
  set_option synthInstance.maxSize 8192 in
    decide +kernel
