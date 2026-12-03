import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8294 :
    let ways := fun (keep : Bool) (_ : Unit) => ((List.range 81).filter (fun k => if keep then (((0 : Nat) != ((k / 1) % 3)) && ((0 : Nat) != ((k / 9) % 3)) && ((1 : Nat) != ((k / 1) % 3)) && ((1 : Nat) != ((k / 3) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3))) && (((((k / 3) % 3) != 2) && (((k / 9) % 3) != 2)) || ((((k / 9) % 3) != 2) && (((k / 27) % 3) != 2))) else (((0 : Nat) != ((k / 1) % 3)) && ((0 : Nat) != ((k / 9) % 3)) && ((1 : Nat) != ((k / 1) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3))) && (((((k / 9) % 3) != 2) && (((k / 27) % 3) != 2))))).length; ways true () = 3 ∧ ways false () = 2 := by
  decide
