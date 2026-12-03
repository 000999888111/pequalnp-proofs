import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7770 : (let ways := fun (a b : Fin 3) => ((List.range 81).filter (fun code => (3 : Nat).testBit ((code / 1) % 3) && (6 : Nat).testBit ((code / 27) % 3) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (b.val != ((code / 9) % 3)) && (b.val != ((code / 27) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways a b = (([1, 2, 2, 2, 1, 1, 1, 1, 1] : List Nat).getD (3 * a.val + b.val) 0)) := by
  decide
