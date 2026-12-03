import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7819 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit b.val && (3 : Nat).testBit ((code / 1) % 3) && (a.val != b.val) && (!keep || (a.val != ((code / 1) % 3))) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 2, 0, 2, 0, 0, 3, 3, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 3, 0, 3, 0, 0, 3, 3, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways a b
  fin_cases a <;> fin_cases b <;> simp only [ways] <;> decide
