import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8022 :
    let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 27).any (fun k => (3 : Nat).testBit b.val && (6 : Nat).testBit c.val && (5 : Nat).testBit ((k / 1) % 3) && (3 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (!keep || (((k / 3) % 3) != ((k / 9) % 3)))); ∀ a b c : Fin 3, feasible true a b c = (8921090 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (13131778 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
