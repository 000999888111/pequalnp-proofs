import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7860 : (let feasible := fun (a b c : Fin 3) => (List.range 81).any (fun k => (a.val != ((k / 9) % 3)) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 9) % 3) != ((k / 27) % 3))); ∀ a b c : Fin 3, feasible a b c = (83865593 : Nat).testBit (9 * a.val + 3 * b.val + c.val)) := by
  decide
