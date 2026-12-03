import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8491 :
  let base := fun (a b : Fin 3) => ((List.range 243).filter (fun k => (5 : Nat).testBit a.val && (6 : Nat).testBit b.val && (5 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 27) % 3) && (a.val != b.val) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 27) % 3) != ((k / 81) % 3)))).length; let split := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (5 : Nat).testBit a.val && (6 : Nat).testBit b.val && (5 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 27) % 3) && (a.val != b.val) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 1) % 3) != ((k / 243) % 3)) && (((k / 3) % 3) != ((k / 243) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 27) % 3) != ((k / 81) % 3)))).length; ∀ a b : Fin 3, base a b = ([0,11,6,0,0,0,0,16,0] : List Nat).getD (3*a.val+b.val) 0 ∧ split a b = ([0,21,10,0,0,0,0,32,0] : List Nat).getD (3*a.val+b.val) 0 := by
  decide +kernel
