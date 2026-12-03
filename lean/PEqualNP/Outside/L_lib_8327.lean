import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8327 :
    let ways := fun (flip : Bool) (_ : Unit) => ((List.range 81).filter (fun k => (((k / 1) % 3) != (0 + 0) % 3) && (((k / 3) % 3) != (0 + 2) % 3) && (((k / 9) % 3) != (0 + 1) % 3) && (((k / 27) % 3) != (0 + 2) % 3) && (((k / 9) % 3) != (((k / 1) % 3) + (if flip then 0 else 2)) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + 0) % 3) && (((k / 27) % 3) != (((k / 3) % 3) + 0) % 3) && (((k / 27) % 3) != (((k / 9) % 3) + 0) % 3))).length; ways false () = 4 ∧ ways true () = 2 := by
  decide
