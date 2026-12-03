import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_7930 :
  let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (3 : Nat).testBit b.val && (5 : Nat).testBit c.val && (3 : Nat).testBit ((k / 1) % 3) && (6 : Nat).testBit ((k / 9) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (a.val != c.val) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 3) % 3)) && (!keep || (c.val != ((k / 27) % 3))) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([0,0,1,0,0,0,0,0,0,0,0,1,2,0,1,0,0,0,2,0,0,3,0,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([0,0,2,0,0,0,0,0,0,1,0,1,3,0,3,0,0,0,4,0,0,3,0,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  decide
