import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8439 :
    let base := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (6 : Nat).testBit a.val && (5 : Nat).testBit ((k / 9) % 3) && (6 : Nat).testBit ((k / 27) % 3) && (3 : Nat).testBit ((k / 81) % 3) && (5 : Nat).testBit ((k / 243) % 3) && (a.val != ((k / 27) % 3)) && (a.val != ((k / 81) % 3)) && (b.val != ((k / 81) % 3)) && (b.val != ((k / 243) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 243) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)) && (((k / 27) % 3) != ((k / 243) % 3)) && (((k / 81) % 3) != ((k / 243) % 3)))).length; ∀ a b : Fin 3, base a b = ([0,0,0,0,0,0,3,3,3] : List Nat).getD (3*a.val+b.val) 0 := by
  intro base a b
  fin_cases a <;> fin_cases b <;> simp only [base] <;> decide +kernel
