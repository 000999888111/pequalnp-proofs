import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8397

end PEqualNP.Outside.L_lib_8397

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_8397 : let ways := fun (keep : Bool) (_ : Unit) => ((List.range 81).filter (fun k => if keep then ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 1) % 3)) && ((0 : Nat) != ((k / 3) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) else ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 1) % 3)) && ((0 : Nat) != ((k / 3) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)))).length; ways true () = 7 ∧ ways false () = 4 := by
  intro ways
  simp only [ways]
  decide +kernel
