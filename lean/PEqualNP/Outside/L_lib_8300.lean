import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8300 :
    let ways := fun (flip : Bool) (_ : Unit) => ((List.range 729).filter (fun k => (((k / 1) % 3) != (0 + 2) % 3) && (((k / 3) % 3) != (0 + 2) % 3) && (((k / 9) % 3) != (0 + 2) % 3) && (((k / 27) % 3) != (0 + 1) % 3) && (((k / 81) % 3) != (0 + 0) % 3) && (((k / 243) % 3) != (0 + 0) % 3) && (((k / 81) % 3) != (((k / 3) % 3) + (if flip then 2 else 1)) % 3) && (((k / 243) % 3) != (((k / 3) % 3) + 0) % 3) && (((k / 27) % 3) != (((k / 9) % 3) + 0) % 3) && (((k / 243) % 3) != (((k / 81) % 3) + 2) % 3))).length; ways false () = 12 ∧ ways true () = 24 := by
  decide +kernel
