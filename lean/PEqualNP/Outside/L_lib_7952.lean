import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7952 :
    let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (3 : Nat).testBit c.val && (3 : Nat).testBit ((k / 1) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 1) % 3)) && (!keep || (c.val != ((k / 9) % 3))) && (((k / 3) % 3) != ((k / 9) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([4,0,0,2,0,0,2,0,0,0,2,0,0,4,0,0,2,0,0,2,0,2,0,0,2,2,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([4,0,0,2,0,0,2,0,0,0,2,0,0,4,0,0,2,0,2,2,0,2,2,0,4,4,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  intro ways a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [ways] <;> decide
