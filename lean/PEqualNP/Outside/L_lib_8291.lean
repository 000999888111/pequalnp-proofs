import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8291 :
    let ways := fun (flip : Bool) (_ : Unit) => ((List.range 243).filter (fun k => (((k / 1) % 3) != (0 + 1) % 3) && (((k / 9) % 3) != (0 + 1) % 3) && (((k / 81) % 3) != (0 + 1) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 9) % 3) != (((k / 1) % 3) + (if flip then 1 else 0)) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 81) % 3) != (((k / 1) % 3) + 0) % 3) && (((k / 81) % 3) != (((k / 3) % 3) + 0) % 3) && (((k / 27) % 3) != (((k / 9) % 3) + 0) % 3) && (((k / 81) % 3) != (((k / 9) % 3) + 1) % 3) && (((k / 81) % 3) != (((k / 27) % 3) + 0) % 3))).length; ways false () = 5 ∧ ways true () = 1 := by
  decide
