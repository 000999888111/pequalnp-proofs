import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8002 :
  let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 27).any (fun k => (6 : Nat).testBit a.val && (3 : Nat).testBit b.val && (3 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 3) % 3)) && (b.val != c.val) && (b.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (!keep || (((k / 3) % 3) != ((k / 9) % 3)))); ∀ a b c : Fin 3, feasible true a b c = (3689472 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (12078080 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  decide
