import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132350_aux

theorem PEqualNP.Outside.L_meta_132350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14747129340227245056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132350_aux.witness (by decide +kernel)
