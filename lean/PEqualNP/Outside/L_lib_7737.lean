import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7737 : let ways := fun (a b : Fin 3) => ((List.range 243).filter (fun code => (6 : Nat).testBit a.val && (6 : Nat).testBit b.val && (3 : Nat).testBit ((code / 1) % 3) && (3 : Nat).testBit ((code / 9) % 3) && (a.val != b.val) && (a.val != ((code / 27) % 3)) && (b.val != ((code / 1) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 81) % 3)) && (((code / 27) % 3) != ((code / 81) % 3)))).length; ∀ a b : Fin 3, ways a b = (([0, 0, 0, 0, 0, 11, 0, 5, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  decide
