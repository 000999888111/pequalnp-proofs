import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8270 :
    let ways := fun (flip : Bool) (_ : Unit) => ((List.range 81).filter (fun k => (((k / 3) % 3) != (0 + (if flip then 1 else 0)) % 3) && (((k / 9) % 3) != (0 + 0) % 3) && (((k / 27) % 3) != (0 + 0) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 9) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + 0) % 3) && (((k / 27) % 3) != (((k / 3) % 3) + 1) % 3) && (((k / 27) % 3) != (((k / 9) % 3) + 2) % 3))).length; ways false () = 2 ∧ ways true () = 3 := by
  decide
