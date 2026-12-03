import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_7981 :
  let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 81).any (fun k => (5 : Nat).testBit a.val && (6 : Nat).testBit ((k / 3) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (!keep || (((k / 9) % 3) != ((k / 27) % 3)))); ∀ a b c : Fin 3, feasible true a b c = (131334151 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (133955591 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  decide
