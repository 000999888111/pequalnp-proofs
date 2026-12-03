import Mathlib

theorem PEqualNP.Outside.L_lib_7891 :
    let feasible := fun (a b c : Fin 3) => (List.range 9).any (fun k => (5 : Nat).testBit a.val && (6 : Nat).testBit ((k / 3) % 3) && (a.val != ((k / 1) % 3)) && (b.val != c.val) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 1) % 3)) && (((k / 1) % 3) != ((k / 3) % 3))); ∀ a b c : Fin 3, feasible a b c = (45613294 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  dsimp only
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
