import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135536_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135536_aux

theorem PEqualNP.Outside.L_meta_135536 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12922515084485324800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135536_aux.witness (by decide +kernel)
