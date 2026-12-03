import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135172_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [14, 2]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135172_aux

theorem PEqualNP.Outside.L_meta_135172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446473843212880440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135172_aux.witness (by decide +kernel)
