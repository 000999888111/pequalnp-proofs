import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7919 :
    let feasible := fun (a b c : Fin 3) => (List.range 81).any (fun k => (3 : Nat).testBit b.val && (5 : Nat).testBit c.val && (3 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible a b c = (9458189 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
