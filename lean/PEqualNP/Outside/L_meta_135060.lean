import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135060_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135060_aux

theorem PEqualNP.Outside.L_meta_135060 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493570297973440524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135060_aux.witness (by decide +kernel)
