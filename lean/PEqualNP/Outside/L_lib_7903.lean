import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7903 :
    let feasible := fun (a b c : Fin 3) => (List.range 27).any (fun k => (5 : Nat).testBit b.val && (5 : Nat).testBit ((k / 3) % 3) && (3 : Nat).testBit ((k / 9) % 3) && (a.val != c.val) && (a.val != ((k / 1) % 3)) && (b.val != c.val) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 1) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible a b c = (559236 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
