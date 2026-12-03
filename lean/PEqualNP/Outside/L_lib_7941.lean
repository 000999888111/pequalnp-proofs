import Mathlib

theorem PEqualNP.Outside.L_lib_7941 :
    let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 9).any (fun k => (5 : Nat).testBit a.val && (3 : Nat).testBit b.val && (5 : Nat).testBit ((k / 1) % 3) && (a.val != b.val) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 1) % 3)) && (!keep || (c.val != ((k / 3) % 3)))); ∀ a b c : Fin 3, feasible true a b c = (12845080 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (15466552 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  dsimp only
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
