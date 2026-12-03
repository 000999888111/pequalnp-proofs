import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7783 : (let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit a.val && (5 : Nat).testBit ((code / 1) % 3) && (5 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 3) % 3)) && (!keep || (b.val != ((code / 1) % 3))) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 1, 1, 1, 2, 1, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([1, 1, 1, 2, 2, 2, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0)) := by
  decide
