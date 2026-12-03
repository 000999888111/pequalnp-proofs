import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7955 :
    let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 27).any (fun k => (5 : Nat).testBit a.val && (5 : Nat).testBit b.val && (5 : Nat).testBit c.val && (a.val != ((k / 1) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 9) % 3)) && (!keep || (((k / 1) % 3) != ((k / 9) % 3))) && (((k / 3) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible true a b c = (84934725 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (85197125 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  intro feasible a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [feasible] <;> decide
