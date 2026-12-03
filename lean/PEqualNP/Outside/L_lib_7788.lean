import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7788 : (let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (5 : Nat).testBit a.val && (3 : Nat).testBit b.val && (5 : Nat).testBit ((code / 1) % 3) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (!keep || (((code / 3) % 3) != ((code / 9) % 3))))).length; ∀ a b : Fin 3, ways true a b = (([3, 3, 0, 0, 0, 0, 2, 3, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([4, 4, 0, 0, 0, 0, 4, 4, 0] : List Nat).getD (3 * a.val + b.val) 0)) := by
  decide
