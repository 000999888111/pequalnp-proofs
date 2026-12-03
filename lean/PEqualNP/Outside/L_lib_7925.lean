import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7925 :
    let feasible := fun (a b c : Fin 3) => (List.range 9).any (fun k => (6 : Nat).testBit a.val && (5 : Nat).testBit b.val && (3 : Nat).testBit c.val && (3 : Nat).testBit ((k / 1) % 3) && (a.val != ((k / 1) % 3)) && (b.val != c.val) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3))); ∀ a b c : Fin 3, feasible a b c = (50889728 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  decide +kernel
