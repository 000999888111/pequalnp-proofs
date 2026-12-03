import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7749 : (let ways := fun (a b : Fin 3) => ((List.range 27).filter (fun code => (5 : Nat).testBit a.val && (a.val != ((code / 3) % 3)) && (b.val != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways a b = (([6, 5, 5, 0, 0, 0, 5, 5, 6] : List Nat).getD (3 * a.val + b.val) 0)) := by
  decide
