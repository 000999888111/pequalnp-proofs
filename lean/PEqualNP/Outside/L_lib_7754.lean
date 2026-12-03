import Mathlib.Tactic.FinCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7754 : let ways := fun (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit a.val && (5 : Nat).testBit b.val && (6 : Nat).testBit ((code / 1) % 3) && (3 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([1, 0, 3, 1, 0, 2, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways a b
  fin_cases a <;> fin_cases b <;> rfl
