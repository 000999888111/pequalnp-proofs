import PEqualNP.Defs

-- Kernel decision method adapted from lean/PEqualNP/Outside/L_lib_7734.lean at
-- 373a17aee877c7104f553913590a583fb454e05c, for three indices and both counts.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7934 : let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (5 : Nat).testBit a.val && (5 : Nat).testBit ((k / 1) % 3) && (3 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 3) % 3)) && (!keep || (a.val != ((k / 27) % 3))) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 9) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([2,0,2,0,0,0,4,2,2,0,0,0,0,0,0,0,0,0,2,2,4,4,2,6,4,0,4] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([2,0,2,6,2,4,8,4,4,0,0,0,0,0,0,0,0,0,2,2,4,4,2,6,4,0,4] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  set_option synthInstance.maxSize 8192 in
    decide +kernel
