import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7753 : (let ways := fun (a b : Fin 3) => ((List.range 27).filter (fun code => (6 : Nat).testBit a.val && (a.val != ((code / 1) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways a b = (([0, 0, 0, 3, 6, 3, 3, 3, 6] : List Nat).getD (3 * a.val + b.val) 0)) := by
  decide
