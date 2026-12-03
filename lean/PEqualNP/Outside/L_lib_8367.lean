import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8367

end PEqualNP.Outside.L_lib_8367

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_8367 : let ways := fun (flip : Bool) (_ : Unit) => ((List.range 81).filter (fun k => (((k / 3) % 3) != (0 + 0) % 3) && (((k / 9) % 3) != (0 + 0) % 3) && (((k / 27) % 3) != (0 + 0) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + (if flip then 0 else 2)) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 9) % 3) != (((k / 3) % 3) + 1) % 3) && (((k / 27) % 3) != (((k / 3) % 3) + 0) % 3))).length; ways false () = 3 ∧ ways true () = 5 := by
  intro ways
  simp only [ways]
  decide +kernel
