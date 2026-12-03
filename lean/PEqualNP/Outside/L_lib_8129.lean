import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8129 :
  let ways := fun (_ : Unit) => ((List.range 729).filter (fun k => (((0 : Nat) != ((k / 81) % 3)) && ((0 : Nat) != ((k / 243) % 3)) && ((1 : Nat) != ((k / 3) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && ((1 : Nat) != ((k / 243) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 27) % 3) != ((k / 81) % 3)) && (((k / 81) % 3) != ((k / 243) % 3))) && (((((k / 1) % 3) != 2) && (((k / 3) % 3) != 2) && (((k / 9) % 3) != 2) && (((k / 81) % 3) != 2)) || ((((k / 27) % 3) != 2) && (((k / 81) % 3) != 2)) || ((((k / 81) % 3) != 2) && (((k / 243) % 3) != 2))))).length; ways () = 1 := by
  decide +kernel
