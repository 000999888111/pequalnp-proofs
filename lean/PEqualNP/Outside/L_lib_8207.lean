import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8207 :
    let ways := fun (_ : Unit) => ((List.range 81).filter (fun k => (((k / 3) % 3) != (0 + 2) % 3) && (((k / 9) % 3) != (0 + 1) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 9) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 9) % 3) != (((k / 3) % 3) + 0) % 3) && (((k / 27) % 3) != (((k / 3) % 3) + 0) % 3) && (((k / 27) % 3) != (((k / 9) % 3) + 1) % 3))).length; ways () = 5 := by
  decide
