import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7947 : (let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 27).any (fun k => (6 : Nat).testBit ((k / 1) % 3) && (3 : Nat).testBit ((k / 9) % 3) && (a.val != c.val) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != c.val) && (!keep || (b.val != ((k / 3) % 3))) && (c.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 3) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible true a b c = (19437730 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (53008550 : Nat).testBit (9 * a.val + 3 * b.val + c.val)) := by
  decide +kernel
