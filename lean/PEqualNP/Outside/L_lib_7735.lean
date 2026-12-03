import Mathlib.Tactic.FinCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7735 :
    let ways := fun (a b : Fin 3) => ((List.range 27).filter (fun code => (6 : Nat).testBit a.val && (3 : Nat).testBit b.val && (a.val != ((code / 1) % 3)) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 3) % 3)) && (b.val != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways a b = (([0, 0, 0, 3, 4, 0, 3, 3, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways a b
  fin_cases a <;> fin_cases b <;> decide
