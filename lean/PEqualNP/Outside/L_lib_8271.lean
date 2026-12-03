import PEqualNP.Defs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_8271 : (let ways := fun (_ : Unit) => ((List.range 81).filter (fun k => ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 3) % 3)) && ((1 : Nat) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)))).length; ways () = 6) := by
  decide +kernel
