import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7816 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (6 : Nat).testBit b.val && (3 : Nat).testBit ((code / 1) % 3) && (6 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 3) % 3)) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 9) % 3)) && (!keep || (((code / 1) % 3) != ((code / 3) % 3))))).length; ∀ a b : Fin 3, ways true a b = (([0, 2, 3, 0, 2, 2, 0, 1, 2] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 2, 4, 0, 2, 2, 0, 1, 4] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways a b
  fin_cases a <;> fin_cases b <;> simp only [ways] <;> decide
