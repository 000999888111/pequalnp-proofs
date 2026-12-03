import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8499 :
  let base := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (3 : Nat).testBit a.val && (3 : Nat).testBit b.val && (3 : Nat).testBit ((k / 27) % 3) && (3 : Nat).testBit ((k / 81) % 3) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 243) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 243) % 3)))).length; let split := fun (a b : Fin 3) => ((List.range 2187).filter (fun k => (3 : Nat).testBit a.val && (3 : Nat).testBit b.val && (3 : Nat).testBit ((k / 27) % 3) && (3 : Nat).testBit ((k / 81) % 3) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 243) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 243) % 3)) && (((k / 9) % 3) != ((k / 729) % 3)) && (((k / 81) % 3) != ((k / 729) % 3)))).length; ∀ a b : Fin 3, base a b = ([7,10,0,10,7,0,0,0,0] : List Nat).getD (3*a.val+b.val) 0 ∧ split a b = ([17,22,0,22,17,0,0,0,0] : List Nat).getD (3*a.val+b.val) 0 := by
  decide +kernel
