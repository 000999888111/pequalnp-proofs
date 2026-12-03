import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7948 : (let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (5 : Nat).testBit c.val && (5 : Nat).testBit ((k / 1) % 3) && (3 : Nat).testBit ((k / 9) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (!keep || (b.val != ((k / 27) % 3))) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([4,0,0,0,0,0,0,0,2,0,0,0,1,0,1,0,0,1,2,0,0,0,0,1,0,0,6] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([4,0,2,0,0,0,2,0,2,0,0,0,1,0,1,0,0,1,2,0,2,0,0,1,3,0,6] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0) := by
  decide +kernel
