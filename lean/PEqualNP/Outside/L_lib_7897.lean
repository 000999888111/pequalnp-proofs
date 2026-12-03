import Mathlib

theorem PEqualNP.Outside.L_lib_7897 :
    let feasible := fun (a b c : Fin 3) => (List.range 27).any (fun k => (6 : Nat).testBit ((k / 9) % 3) && (a.val != ((k / 3) % 3)) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible a b c = (114779655 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  dsimp only
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
