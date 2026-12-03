import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8464 :
    let base := fun (a b : Fin 3) => ((List.range 243).filter (fun k => (5 : Nat).testBit b.val && (a.val != ((k / 9) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)))).length; ∀ a b : Fin 3, base a b = ([20,0,11,11,0,11,11,0,20] : List Nat).getD (3*a.val+b.val) 0 := by
  intro base a b
  fin_cases a <;> fin_cases b <;> simp only [base] <;> decide
