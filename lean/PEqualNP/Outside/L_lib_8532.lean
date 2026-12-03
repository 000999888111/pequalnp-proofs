import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8532 :
  let base := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (5 : Nat).testBit b.val && (3 : Nat).testBit ((k / 3) % 3) && (5 : Nat).testBit ((k / 9) % 3) && (6 : Nat).testBit ((k / 243) % 3) && (a.val != b.val) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 243) % 3)) && (((k / 3) % 3) != ((k / 243) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)) && (((k / 27) % 3) != ((k / 81) % 3)) && (((k / 81) % 3) != ((k / 243) % 3)))).length; let split := fun (a b : Fin 3) => ((List.range 2187).filter (fun k => (5 : Nat).testBit b.val && (3 : Nat).testBit ((k / 3) % 3) && (5 : Nat).testBit ((k / 9) % 3) && (6 : Nat).testBit ((k / 243) % 3) && (a.val != b.val) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 729) % 3)) && (((k / 3) % 3) != ((k / 243) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)) && (((k / 27) % 3) != ((k / 81) % 3)) && (((k / 81) % 3) != ((k / 243) % 3)) && (((k / 243) % 3) != ((k / 729) % 3)))).length; ∀ a b : Fin 3, base a b = ([0,0,15,9,0,24,3,0,0] : List Nat).getD (3*a.val+b.val) 0 ∧ split a b = ([0,0,25,15,0,40,5,0,0] : List Nat).getD (3*a.val+b.val) 0 := by
  decide +kernel
