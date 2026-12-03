import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8526 :
  let base := fun (a b : Fin 3) => ((List.range 243).filter (fun k => (3 : Nat).testBit ((k / 27) % 3) && (6 : Nat).testBit ((k / 81) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (b.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)))).length; let split := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (3 : Nat).testBit ((k / 27) % 3) && (6 : Nat).testBit ((k / 81) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 9) % 3)) && (b.val != ((k / 27) % 3)) && (b.val != ((k / 243) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 243) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)))).length; ∀ a b : Fin 3, base a b = ([2,0,3,0,5,4,3,4,10] : List Nat).getD (3*a.val+b.val) 0 ∧ split a b = ([6,0,9,0,15,12,9,12,30] : List Nat).getD (3*a.val+b.val) 0 := by
  decide +kernel
