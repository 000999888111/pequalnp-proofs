import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7898 :
    let ways := fun (a b c : Fin 3) => ((List.range 27).filter (fun k => (6 : Nat).testBit ((k / 3) % 3) && (a.val != b.val) && (a.val != c.val) && (a.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)))).length; ∀ a b c : Fin 3, ways a b c = ([0,0,0,0,0,2,0,2,0,2,0,4,0,0,0,2,0,2,2,4,0,2,2,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  intro ways a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [ways] <;> decide
