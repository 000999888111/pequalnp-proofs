import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135345_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 4]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135345_aux

theorem PEqualNP.Outside.L_meta_135345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2239395949734504960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135345_aux.witness (by decide +kernel)
