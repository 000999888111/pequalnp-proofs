import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7959 :
    let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 81).any (fun k => (5 : Nat).testBit c.val && (3 : Nat).testBit ((k / 1) % 3) && (6 : Nat).testBit ((k / 9) % 3) && (a.val != b.val) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (!keep || (c.val != ((k / 3) % 3))) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3))); ∀ a b c : Fin 3, feasible true a b c = (9830728 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (11962728 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
