import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7820 :
    let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (5 : Nat).testBit b.val && (3 : Nat).testBit ((code / 3) % 3) && (6 : Nat).testBit ((code / 9) % 3) && (5 : Nat).testBit ((code / 27) % 3) && (a.val != b.val) && (a.val != ((code / 3) % 3)) && (!keep || (a.val != ((code / 9) % 3))) && (a.val != ((code / 27) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 9) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 0, 1, 1, 0, 1, 2, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 0, 1, 3, 0, 1, 3, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways a b
  fin_cases a <;> fin_cases b <;> simp only [ways] <;> decide
