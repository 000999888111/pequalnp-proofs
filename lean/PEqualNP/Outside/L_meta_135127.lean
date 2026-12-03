import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135127_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135127_aux

theorem PEqualNP.Outside.L_meta_135127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17208149197733202063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135127_aux.witness (by decide +kernel)
