import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8274 :
  let ways := fun (keep : Bool) (_ : Unit) => ((List.range 243).filter (fun k => if keep then (((0 : Nat) != ((k / 3) % 3)) && ((0 : Nat) != ((k / 27) % 3)) && ((0 : Nat) != ((k / 81) % 3)) && ((1 : Nat) != ((k / 9) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 81) % 3))) && (((((k / 3) % 3) != 2) && (((k / 9) % 3) != 2)) || ((((k / 9) % 3) != 2) && (((k / 27) % 3) != 2)) || ((((k / 9) % 3) != 2) && (((k / 81) % 3) != 2))) else (((0 : Nat) != ((k / 3) % 3)) && ((0 : Nat) != ((k / 27) % 3)) && ((1 : Nat) != ((k / 9) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 81) % 3))) && (((((k / 3) % 3) != 2) && (((k / 9) % 3) != 2)) || ((((k / 9) % 3) != 2) && (((k / 27) % 3) != 2))))).length; ways true () = 4 ∧ ways false () = 3 := by
  decide +kernel
