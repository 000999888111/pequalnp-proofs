import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8309

end PEqualNP.Outside.L_lib_8309

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_8309 : let ways := fun (flip : Bool) (_ : Unit) => ((List.range 243).filter (fun k => (((k / 1) % 3) != (0 + (if flip then 0 else 2)) % 3) && (((k / 9) % 3) != (0 + 1) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + 0) % 3) && (((k / 9) % 3) != (((k / 3) % 3) + 2) % 3) && (((k / 27) % 3) != (((k / 3) % 3) + 2) % 3) && (((k / 81) % 3) != (((k / 9) % 3) + 2) % 3))).length; ways false () = 16 ∧ ways true () = 18 := by
  intro ways
  simp only [ways]
  decide +kernel
