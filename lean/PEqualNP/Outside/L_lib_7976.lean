import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_7976 :
  let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (5 : Nat).testBit ((k / 1) % 3) && (6 : Nat).testBit ((k / 3) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (!keep || (a.val != ((k / 1) % 3))) && (a.val != ((k / 9) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 9) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([1,0,1,0,0,0,0,0,0,2,1,1,6,2,4,1,0,1,0,0,0,0,0,0,2,1,1] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([5,2,3,2,1,1,0,0,0,2,1,1,6,2,4,1,0,1,0,0,0,1,0,1,4,1,3] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  decide
