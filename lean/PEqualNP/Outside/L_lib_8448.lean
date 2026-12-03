import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8448 :
    let base := fun (a b : Fin 3) => ((List.range 243).filter (fun k => (6 : Nat).testBit b.val && (3 : Nat).testBit ((k / 1) % 3) && (3 : Nat).testBit ((k / 3) % 3) && (3 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 1) % 3) != ((k / 81) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3)) && (((k / 27) % 3) != ((k / 81) % 3)))).length; ∀ a b : Fin 3, base a b = ([0,1,2,0,2,2,0,6,4] : List Nat).getD (3*a.val+b.val) 0 := by
  decide +kernel
