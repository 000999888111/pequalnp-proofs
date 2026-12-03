import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131803_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_131803_aux

theorem PEqualNP.Outside.L_meta_131803 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1155737263591320298 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131803_aux.witness (by decide +kernel)
