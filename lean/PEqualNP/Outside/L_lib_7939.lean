import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7939 : (let feasible := fun (keep : Bool) (a b c : Fin 3) => (List.range 27).any (fun k => (3 : Nat).testBit a.val && (6 : Nat).testBit b.val && (6 : Nat).testBit ((k / 1) % 3) && (5 : Nat).testBit ((k / 3) % 3) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 1) % 3)) && (b.val != ((k / 3) % 3)) && (!keep || (b.val != ((k / 9) % 3))) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible true a b c = (143704 : Nat).testBit (9 * a.val + 3 * b.val + c.val) ∧ feasible false a b c = (176472 : Nat).testBit (9 * a.val + 3 * b.val + c.val)) := by
  decide
