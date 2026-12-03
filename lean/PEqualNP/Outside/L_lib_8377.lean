import Mathlib

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_8377 :
  let ways := fun (keep : Bool) (_ : Unit) => ((List.range 729).filter (fun k => if keep then ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 3) % 3)) && ((0 : Nat) != ((k / 27) % 3)) && ((0 : Nat) != ((k / 81) % 3)) && ((1 : Nat) != ((k / 9) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 243) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) else ((0 : Nat) != (1 : Nat)) && ((0 : Nat) != ((k / 3) % 3)) && ((0 : Nat) != ((k / 27) % 3)) && ((0 : Nat) != ((k / 81) % 3)) && ((1 : Nat) != ((k / 9) % 3)) && ((1 : Nat) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 243) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)))).length; ways true () = 12 ∧ ways false () = 8 := by
  dsimp only
  constructor <;> decide
