import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8345 :
    let ways := fun (flip : Bool) (_ : Unit) => ((List.range 729).filter (fun k => (((k / 243) % 3) != (0 + 1) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 81) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 243) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 9) % 3) != (((k / 3) % 3) + (if flip then 1 else 0)) % 3) && (((k / 81) % 3) != (((k / 3) % 3) + 1) % 3) && (((k / 243) % 3) != (((k / 3) % 3) + 1) % 3) && (((k / 243) % 3) != (((k / 9) % 3) + 1) % 3) && (((k / 243) % 3) != (((k / 27) % 3) + 0) % 3))).length; ways false () = 8 ∧ ways true () = 14 := by
  decide +kernel
