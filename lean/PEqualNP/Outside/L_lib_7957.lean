import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7957 :
    let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 81).any (fun k => (6 : Nat).testBit a.val && (5 : Nat).testBit ((k / 1) % 3) && (3 : Nat).testBit ((k / 9) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 1) % 3)) && (!keep || (a.val != ((k / 3) % 3))) && (b.val != c.val) && (b.val != ((k / 9) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 27) % 3))); ∀ a b c : Fin 3, feasible true a b c = (28429312 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (61987840 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
