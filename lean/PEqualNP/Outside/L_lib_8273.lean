import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8273 :
  let ways := fun (flip : Bool) (_ : Unit) => ((List.range 729).filter (fun k => (((k / 3) % 3) != (0 + 2) % 3) && (((k / 9) % 3) != (0 + 2) % 3) && (((k / 27) % 3) != (0 + 0) % 3) && (((k / 243) % 3) != (0 + 1) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 9) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + (if flip then 1 else 0)) % 3) && (((k / 9) % 3) != (((k / 3) % 3) + 2) % 3) && (((k / 81) % 3) != (((k / 3) % 3) + 2) % 3) && (((k / 243) % 3) != (((k / 3) % 3) + 1) % 3) && (((k / 81) % 3) != (((k / 9) % 3) + 2) % 3) && (((k / 81) % 3) != (((k / 27) % 3) + 0) % 3) && (((k / 243) % 3) != (((k / 27) % 3) + 0) % 3))).length; ways false () = 7 ∧ ways true () = 4 := by
  decide +kernel
