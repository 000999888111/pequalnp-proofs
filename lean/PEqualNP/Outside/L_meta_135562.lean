import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135562_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135562_aux

theorem PEqualNP.Outside.L_meta_135562 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152643547387269120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135562_aux.witness (by decide +kernel)
