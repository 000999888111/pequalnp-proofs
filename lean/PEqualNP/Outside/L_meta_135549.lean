import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135549_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [14, 1]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_135549_aux

theorem PEqualNP.Outside.L_meta_135549 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5039510319262107784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135549_aux.witness (by decide +kernel)
