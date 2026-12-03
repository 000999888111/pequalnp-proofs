import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8088 :
    let left := fun (a b c : Nat) => ((List.range 9).filter (fun k => (3 : Nat).testBit c && (a != ((k / 1) % 3)) && (a != ((k / 3) % 3)) && (b != ((k / 1) % 3)) && (b != ((k / 3) % 3)) && (c != ((k / 3) % 3)))).length; let right := fun (a b c : Nat) => ((List.range 9).filter (fun k => (3 : Nat).testBit c && (3 : Nat).testBit ((k / 1) % 3) && (5 : Nat).testBit ((k / 3) % 3) && (a != ((k / 1) % 3)) && (a != ((k / 3) % 3)) && (b != ((k / 1) % 3)) && (b != ((k / 3) % 3)) && (c != ((k / 1) % 3)) && (c != ((k / 3) % 3)))).length; let ways := fun (twist : Bool) (a : Nat) => ((List.range 9).map (fun t => let b := t / 3; let c := t % 3; left a b c * (if twist then right a c b else right a b c))).sum; ∀ a : Fin 3, ways false a.val = ([4,9,3] : List Nat).getD a.val 0 ∧ ways true a.val = ([4,8,1] : List Nat).getD a.val 0 := by
  decide
