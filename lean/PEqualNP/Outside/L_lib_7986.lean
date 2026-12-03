import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7986 : (let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 27).any (fun k => (3 : Nat).testBit a.val && (6 : Nat).testBit ((k / 1) % 3) && (5 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 1) % 3)) && (c.val != ((k / 1) % 3)) && (!keep || (c.val != ((k / 3) % 3))) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible true a b c = (175625 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (179739 : Nat).testBit (9 * a.val + 3 * b.val + c.val)) := by
  decide +kernel
