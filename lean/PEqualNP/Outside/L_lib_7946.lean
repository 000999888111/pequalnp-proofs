import PEqualNP.Defs

-- The kernel-enumeration tactic follows 10c19ba47ff7b946782d82e5b8265af6afa3c97b,
-- lean/PEqualNP/Outside/L_lib_7734.lean, here for three indices and both edge cases.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 8192 in
theorem PEqualNP.Outside.L_lib_7946 :
  let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (5 : Nat).testBit a.val && (6 : Nat).testBit c.val && (6 : Nat).testBit ((k / 1) % 3) && (3 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 3) % 3)) && (!keep || (b.val != ((k / 1) % 3))) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 9) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([0,2,2,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([0,2,2,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  decide +kernel
