import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7913 :
    let feasible := fun (a b c : Fin 3) => (List.range 9).any (fun k => (3 : Nat).testBit a.val && (6 : Nat).testBit b.val && (3 : Nat).testBit c.val && (a.val != b.val) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 3) % 3))); ∀ a b c : Fin 3, feasible a b c = (65624 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
