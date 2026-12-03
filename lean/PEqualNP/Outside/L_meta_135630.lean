import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135630_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_135630_aux

theorem PEqualNP.Outside.L_meta_135630 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801799990607071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135630_aux.witness (by decide +kernel)
