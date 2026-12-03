import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8452 :
    let base := fun (a b : Fin 3) => ((List.range 243).filter (fun k => (3 : Nat).testBit b.val && (6 : Nat).testBit ((k / 9) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (5 : Nat).testBit ((k / 81) % 3) && (a.val != ((k / 9) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)))).length; ∀ a b : Fin 3, base a b = ([4,8,0,1,4,0,0,6,0] : List Nat).getD (3*a.val+b.val) 0 := by
  intro base a b
  fin_cases a <;> fin_cases b <;> simp only [base] <;> decide
