import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7933 :
    let feasible := fun (a b c : Fin 3) => (List.range 27).any (fun k => (6 : Nat).testBit a.val && (3 : Nat).testBit c.val && (6 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 3) % 3))); ∀ a b c : Fin 3, feasible a b c = (21247488 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  decide +kernel
