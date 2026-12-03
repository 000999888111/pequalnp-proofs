import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8456 :
  let base := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (3 : Nat).testBit ((k / 81) % 3) && (3 : Nat).testBit ((k / 243) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 81) % 3)) && (a.val != ((k / 243) % 3)) && (b.val != ((k / 81) % 3)) && (b.val != ((k / 243) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 27) % 3) != ((k / 81) % 3)))).length; ∀ a b : Fin 3, base a b = ([9,0,9,0,9,9,9,9,36] : List Nat).getD (3*a.val+b.val) 0 := by
  decide +kernel
