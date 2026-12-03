import PEqualNP.Defs

-- Kernel computation as in a80c1848fd6b0badead8e0c05292dd2b7966030c:lean/PEqualNP/Outside/L_lib_7734.lean,
-- here with a third finite index and the posted predicate and table.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7847 :
  let ways := fun (a b c : Fin 3) => ((List.range 81).filter (fun k => (6 : Nat).testBit c.val && (5 : Nat).testBit ((k / 3) % 3) && (3 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways a b c = ([0,1,0,0,0,0,0,1,0,0,0,0,0,2,1,0,1,0,0,1,1,0,0,0,0,2,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  set_option synthInstance.maxSize 8192 in
    decide +kernel
