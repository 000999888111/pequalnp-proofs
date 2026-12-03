import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135623_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135623_aux

theorem PEqualNP.Outside.L_meta_135623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565524771002515349 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135623_aux.witness (by decide +kernel)
