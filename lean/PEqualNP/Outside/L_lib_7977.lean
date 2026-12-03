import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7977 : (let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 27).any (fun k => (5 : Nat).testBit c.val && (6 : Nat).testBit ((k / 9) % 3) && (!keep || (a.val != ((k / 9) % 3))) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (((k / 3) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible true a b c = (78039917 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (95869805 : Nat).testBit (9 * a.val + 3 * b.val + c.val)) := by
  decide
