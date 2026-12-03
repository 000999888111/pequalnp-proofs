import Mathlib

theorem PEqualNP.Outside.L_lib_7747 :
    let ways := fun (a b : Fin 3) => ((List.range 27).filter (fun code => (3 : Nat).testBit a.val && (6 : Nat).testBit b.val && (5 : Nat).testBit ((code / 1) % 3) && (a.val != b.val) && (a.val != ((code / 3) % 3)) && (a.val != ((code / 9) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways a b = (([0, 5, 4, 0, 0, 1, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
