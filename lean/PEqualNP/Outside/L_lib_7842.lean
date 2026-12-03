import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7842 :
    let ways := fun (a b c : Fin 3) => ((List.range 27).filter (fun k => (5 : Nat).testBit b.val && (5 : Nat).testBit ((k / 3) % 3) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)))).length; ∀ a b c : Fin 3, ways a b c = ([2,0,0,0,0,0,2,2,0,2,2,2,0,0,0,2,2,2,0,2,2,0,0,0,0,0,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  intro ways a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [ways] <;> decide
