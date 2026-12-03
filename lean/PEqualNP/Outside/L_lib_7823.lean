import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7823 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 9).filter (fun code => (5 : Nat).testBit b.val && (3 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (!keep || (((code / 1) % 3) != ((code / 3) % 3))))).length; ∀ a b : Fin 3, ways true a b = (([1, 0, 1, 1, 0, 1, 0, 0, 2] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([2, 0, 2, 1, 0, 2, 1, 0, 4] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways a b
  fin_cases a <;> fin_cases b <;> simp only [ways] <;> decide
