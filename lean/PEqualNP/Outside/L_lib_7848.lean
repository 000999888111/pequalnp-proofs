import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7848 :
    let feasible := fun (a b c : Fin 3) => (List.range 27).any (fun k => (5 : Nat).testBit a.val && (3 : Nat).testBit b.val && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != c.val) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible a b c = (9437198 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
