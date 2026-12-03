import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_7790 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (3 : Nat).testBit a.val && (5 : Nat).testBit ((code / 1) % 3) && (6 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 1) % 3)) && (!keep || (b.val != ((code / 3) % 3))) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([1, 2, 0, 1, 5, 3, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([2, 2, 0, 2, 6, 4, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  decide
