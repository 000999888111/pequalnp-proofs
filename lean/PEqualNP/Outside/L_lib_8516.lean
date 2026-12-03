import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8516 :
  let base := fun (a b : Fin 3) => ((List.range 243).filter (fun k => (6 : Nat).testBit ((k / 1) % 3) && (5 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 27) % 3)) && (a.val != ((k / 81) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 81) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)))).length; let split := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (6 : Nat).testBit ((k / 1) % 3) && (5 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 27) % 3) && (6 : Nat).testBit ((k / 243) % 3) && (a.val != ((k / 81) % 3)) && (a.val != ((k / 243) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 81) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 27) % 3) != ((k / 243) % 3)))).length; ∀ a b : Fin 3, base a b = ([3,2,2,0,1,0,1,0,1] : List Nat).getD (3*a.val+b.val) 0 ∧ split a b = ([3,2,2,0,1,0,2,0,1] : List Nat).getD (3*a.val+b.val) 0 := by
  decide +kernel
