import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135594_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135594_aux

theorem PEqualNP.Outside.L_meta_135594 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6139063778487173120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135594_aux.witness (by decide +kernel)
