import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_7924 :
  let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 27).filter (fun k => (3 : Nat).testBit a.val && (6 : Nat).testBit c.val && (3 : Nat).testBit ((k / 3) % 3) && (a.val != c.val) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != c.val) && (b.val != ((k / 1) % 3)) && (c.val != ((k / 1) % 3)) && (!keep || (((k / 1) % 3) != ((k / 3) % 3))))).length; ∀ a b c : Fin 3, ways true a b c = ([0,2,0,0,0,2,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([0,2,2,0,0,2,0,2,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  decide
