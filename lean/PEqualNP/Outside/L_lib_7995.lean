import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7995 :
    let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (6 : Nat).testBit a.val && (6 : Nat).testBit ((k / 1) % 3) && (5 : Nat).testBit ((k / 9) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (a.val != b.val) && (a.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (!keep || (c.val != ((k / 3) % 3))) && (c.val != ((k / 9) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,1,1,1,0,1,0,0,2,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([0,0,0,0,0,0,0,0,0,1,4,1,0,0,0,2,5,1,0,1,1,1,2,1,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  intro ways a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [ways] <;> decide
