import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8055 :
    let left := fun (a b c : Nat) => ((List.range 9).filter (fun k => (3 : Nat).testBit b && (5 : Nat).testBit ((k / 3) % 3) && (a != ((k / 1) % 3)) && (a != ((k / 3) % 3)) && (b != ((k / 3) % 3)) && (c != ((k / 1) % 3)) && (c != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)))).length; let right := fun (a b c : Nat) => ((List.range 3).filter (fun k => (6 : Nat).testBit b && (5 : Nat).testBit ((k / 1) % 3) && (a != ((k / 1) % 3)) && (b != ((k / 1) % 3)) && (c != ((k / 1) % 3)))).length; let ways := fun (a : Nat) => ((List.range 9).map (fun t => let b := t / 3; let c := t % 3; left a b c * right a b c)).sum; ∀ a : Fin 3, ways a.val = ([1,4,1] : List Nat).getD a.val 0 := by
  decide
