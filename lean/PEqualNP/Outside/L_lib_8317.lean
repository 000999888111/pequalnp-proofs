import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8317

end PEqualNP.Outside.L_lib_8317

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_8317 : let ways := fun (flip : Bool) (_ : Unit) => ((List.range 729).filter (fun k => (((k / 9) % 3) != (0 + 2) % 3) && (((k / 27) % 3) != (0 + 1) % 3) && (((k / 243) % 3) != (0 + 1) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 9) % 3) != (((k / 3) % 3) + 0) % 3) && (((k / 243) % 3) != (((k / 3) % 3) + (if flip then 2 else 1)) % 3) && (((k / 243) % 3) != (((k / 27) % 3) + 2) % 3) && (((k / 243) % 3) != (((k / 81) % 3) + 0) % 3))).length; ways false () = 28 ∧ ways true () = 36 := by
  intro ways
  simp only [ways]
  decide +kernel
