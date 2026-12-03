import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8242

end PEqualNP.Outside.L_lib_8242

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_8242 : let ways := fun (keep : Bool) (_ : Unit) => ((List.range 243).filter (fun k => if keep then (((0 : Nat) != ((k / 1) % 3)) && ((0 : Nat) != ((k / 3) % 3)) && ((0 : Nat) != ((k / 81) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && ((1 : Nat) != ((k / 81) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 27) % 3))) && (((((k / 1) % 3) != 2) && (((k / 27) % 3) != 2)) || ((((k / 1) % 3) != 2) && (((k / 81) % 3) != 2))) else (((0 : Nat) != ((k / 1) % 3)) && ((0 : Nat) != ((k / 81) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && ((1 : Nat) != ((k / 81) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 27) % 3))) && (((((k / 1) % 3) != 2) && (((k / 27) % 3) != 2)) || ((((k / 1) % 3) != 2) && (((k / 81) % 3) != 2))))).length; ways true () = 1 ∧ ways false () = 2 := by
  intro ways
  simp only [ways]
  decide +kernel
