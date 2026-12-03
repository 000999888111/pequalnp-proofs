import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135280_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135280_aux

theorem PEqualNP.Outside.L_meta_135280 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57515449096623600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135280_aux.witness (by decide +kernel)
