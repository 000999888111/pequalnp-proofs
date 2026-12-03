import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7889 :
    let feasible := fun (a b c : Fin 3) => (List.range 27).any (fun k => (3 : Nat).testBit b.val && (3 : Nat).testBit ((k / 1) % 3) && (a.val != b.val) && (a.val != c.val) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 1) % 3)) && (c.val != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible a b c = (2624048 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
