import Mathlib

theorem PEqualNP.Outside.L_lib_7937 :
  let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 9).any (fun k => (5 : Nat).testBit b.val && (3 : Nat).testBit c.val && (6 : Nat).testBit ((k / 3) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 3) % 3)) && (!keep || (b.val != ((k / 1) % 3))) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3))); ∀ a b c : Fin 3, feasible true a b c = (17106499 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (17139395 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  dsimp only
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
