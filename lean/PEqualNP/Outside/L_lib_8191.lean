import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8191 :
    let ways := fun (_ : Unit) => ((List.range 729).filter (fun k => (((k / 27) % 3) != (0 + 2) % 3) && (((k / 81) % 3) != (0 + 2) % 3) && (((k / 243) % 3) != (0 + 0) % 3) && (((k / 9) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 81) % 3) != (((k / 3) % 3) + 2) % 3) && (((k / 27) % 3) != (((k / 9) % 3) + 0) % 3) && (((k / 243) % 3) != (((k / 9) % 3) + 0) % 3) && (((k / 81) % 3) != (((k / 27) % 3) + 0) % 3))).length; ways () = 20 := by
  decide +kernel
