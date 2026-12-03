import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_7989 :
  let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 27).filter (fun k => (6 : Nat).testBit b.val && (5 : Nat).testBit c.val && (3 : Nat).testBit ((k / 1) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (!keep || (b.val != ((k / 9) % 3))) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([0,0,0,1,0,2,0,0,2,0,0,0,0,0,0,0,0,2,0,0,0,2,0,1,0,0,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  decide
