import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7741 : (let ways := fun (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit ((code / 1) % 3) && (3 : Nat).testBit ((code / 3) % 3) && (a.val != ((code / 1) % 3)) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([0, 0, 0, 0, 0, 0, 1, 1, 2] : List Nat).getD (3 * a.val + b.val) 0)) := by
  decide
