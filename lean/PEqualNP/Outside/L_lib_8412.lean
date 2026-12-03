import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8412 :
  let ways := fun (keep : Bool) (_ : Unit) => ((List.range 729).filter (fun k => if keep then ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 3) % 3)) && ((0 : Nat) != ((k / 27) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 243) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 27) % 3) != ((k / 243) % 3)) && (((k / 81) % 3) != ((k / 243) % 3)) else ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 3) % 3)) && ((0 : Nat) != ((k / 27) % 3)) && ((0 : Nat) != ((k / 243) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 243) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 27) % 3) != ((k / 243) % 3)) && (((k / 81) % 3) != ((k / 243) % 3)))).length; ways true () = 3 ∧ ways false () = 1 := by
  decide +kernel
