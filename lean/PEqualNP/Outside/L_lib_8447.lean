import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8447 :
    let base := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (5 : Nat).testBit b.val && (5 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 243) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 1) % 3) != ((k / 243) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)) && (((k / 27) % 3) != ((k / 243) % 3)))).length; ∀ a b : Fin 3, base a b = ([6,0,2,3,0,3,2,0,6] : List Nat).getD (3*a.val+b.val) 0 := by
  intro base a b
  fin_cases a <;> fin_cases b <;> simp only [base] <;> decide +kernel
