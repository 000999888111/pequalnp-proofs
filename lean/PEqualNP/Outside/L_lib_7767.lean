import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7767 : (let ways := fun (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit a.val && (5 : Nat).testBit b.val && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)))).length; ∀ a b : Fin 3, ways a b = (([2, 0, 3, 3, 0, 3, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0)) := by
  decide
