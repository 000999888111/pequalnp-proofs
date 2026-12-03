import Mathlib

theorem PEqualNP.Outside.L_lib_7932 :
    let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (6 : Nat).testBit ((k / 3) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 9) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != c.val) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 9) % 3)) && (!keep || (c.val != ((k / 27) % 3))) && (((k / 3) % 3) != ((k / 27) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([0,0,0,2,0,0,2,0,0,0,2,0,2,0,2,0,2,0,0,0,2,0,0,2,0,2,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([0,0,2,2,0,0,2,0,0,0,2,0,6,0,4,0,2,0,0,0,2,0,0,2,4,2,0] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  dsimp only
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
