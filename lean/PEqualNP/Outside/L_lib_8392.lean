import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8392 :
    let ways := fun (keep : Bool) (_ : Unit) => ((List.range 243).filter (fun k => if keep then ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 1) % 3)) && ((0 : Nat) != ((k / 3) % 3)) && ((1 : Nat) != ((k / 9) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && ((1 : Nat) != ((k / 81) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)) else ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 1) % 3)) && ((0 : Nat) != ((k / 3) % 3)) && ((0 : Nat) != ((k / 27) % 3)) && ((1 : Nat) != ((k / 9) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && ((1 : Nat) != ((k / 81) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)))).length; ways true () = 8 ∧ ways false () = 4 := by
  intros
  decide
