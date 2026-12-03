import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_135126_aux

theorem PEqualNP.Outside.L_meta_135126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1141676288076939264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135126_aux.witness (by decide +kernel)
