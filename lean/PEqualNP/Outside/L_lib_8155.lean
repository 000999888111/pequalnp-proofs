import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8155 :
    let ways := fun (_ : Unit) => ((List.range 81).filter (fun k => (((0 : Nat) != ((k / 3) % 3)) && ((1 : Nat) != ((k / 1) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 27) % 3))) && (((((k / 1) % 3) != 2) && (((k / 3) % 3) != 2)) || ((((k / 3) % 3) != 2) && (((k / 27) % 3) != 2))))).length; ways () = 6 := by
  decide
