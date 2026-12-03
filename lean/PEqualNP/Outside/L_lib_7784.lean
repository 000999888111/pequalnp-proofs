import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7784 : (let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (6 : Nat).testBit b.val && (6 : Nat).testBit ((code / 1) % 3) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 27) % 3)) && (!keep || (((code / 1) % 3) != ((code / 9) % 3))) && (((code / 1) % 3) != ((code / 27) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 9, 9, 0, 7, 8, 0, 8, 7] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 12, 12, 0, 12, 12, 0, 12, 12] : List Nat).getD (3 * a.val + b.val) 0)) := by
  decide
