import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7944 :
    let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (3 : Nat).testBit a.val && (5 : Nat).testBit b.val && (5 : Nat).testBit ((k / 3) % 3) && (6 : Nat).testBit ((k / 27) % 3) && (a.val != b.val) && (!keep || (a.val != ((k / 1) % 3))) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([0,0,0,0,0,0,2,0,2,0,2,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([0,0,0,0,0,0,4,0,2,2,4,4,0,0,0,4,0,2,0,0,0,0,0,0,0,0,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  intro ways
  decide
