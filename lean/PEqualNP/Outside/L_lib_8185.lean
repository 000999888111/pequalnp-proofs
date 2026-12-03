import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8185 :
    let ways := fun (_ : Unit) => ((List.range 243).filter (fun k => (((k / 3) % 3) != (0 + 1) % 3) && (((k / 9) % 3) != (0 + 1) % 3) && (((k / 81) % 3) != (0 + 0) % 3) && (((k / 9) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 81) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 27) % 3) != (((k / 9) % 3) + 2) % 3) && (((k / 81) % 3) != (((k / 9) % 3) + 1) % 3))).length; ways () = 10 := by
  decide
