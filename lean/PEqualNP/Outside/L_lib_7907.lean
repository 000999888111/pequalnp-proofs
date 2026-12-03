import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7907 :
    let feasible := fun (a b c : Fin 3) => (List.range 81).any (fun k => (3 : Nat).testBit b.val && (6 : Nat).testBit ((k / 1) % 3) && (5 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 27) % 3) && (a.val != b.val) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 9) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 9) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 27) % 3))); ∀ a b c : Fin 3, feasible a b c = (5243920 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
