import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7817 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (5 : Nat).testBit a.val && (3 : Nat).testBit b.val && (3 : Nat).testBit ((code / 27) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 9) % 3)) && (b.val != ((code / 27) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (!keep || (((code / 1) % 3) != ((code / 9) % 3))) && (((code / 1) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([1, 3, 0, 0, 0, 0, 2, 2, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([2, 4, 0, 0, 0, 0, 2, 2, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways a b
  fin_cases a <;> fin_cases b <;> simp only [ways] <;> decide
