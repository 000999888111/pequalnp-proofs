import Mathlib

theorem PEqualNP.Outside.L_lib_7743 :
    let ways := fun (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit a.val && (6 : Nat).testBit ((code / 3) % 3) && (a.val != b.val) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([0, 1, 1, 3, 0, 2, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways a b
  dsimp only [ways]
  fin_cases a <;> fin_cases b <;> decide
