import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7993 :
    let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (3 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (!keep || (((k / 1) % 3) != ((k / 27) % 3))) && (((k / 3) % 3) != ((k / 9) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([1,3,0,2,0,1,3,3,0,1,6,2,1,0,0,2,5,1,0,3,2,1,0,1,1,2,1] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([2,4,0,4,1,1,5,3,1,2,8,2,2,1,0,3,5,1,0,4,2,2,0,1,2,2,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  intro ways a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [ways] <;> decide
