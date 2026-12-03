import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8322 :
    let ways := fun (_ : Unit) => ((List.range 729).filter (fun k => ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 1) % 3)) && ((0 : Nat) != ((k / 27) % 3)) && ((0 : Nat) != ((k / 81) % 3)) && ((1 : Nat) != ((k / 1) % 3)) && ((1 : Nat) != ((k / 9) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 1) % 3) != ((k / 243) % 3)) && (((k / 3) % 3) != ((k / 243) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 243) % 3)) && (((k / 27) % 3) != ((k / 243) % 3)) && (((k / 81) % 3) != ((k / 243) % 3)))).length; ways () = 2 := by
  decide +kernel
