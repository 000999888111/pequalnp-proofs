import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_lib_16707

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

lemma allRows : ∀ a b c d e f : Bool,
    let x : Fin 6 → Bool := ![a, b, c, d, e, f]
    witness.eval (List.ofFn x) = (1389838062636044 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_lib_16707

theorem PEqualNP.Outside.L_lib_16707 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1389838062636044 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨L_lib_16707.witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, L_lib_16707.witness]
  · intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    exact hx ▸ L_lib_16707.allRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
