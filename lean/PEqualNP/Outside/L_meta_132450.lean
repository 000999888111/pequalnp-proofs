import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132450_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132450_aux

theorem PEqualNP.Outside.L_meta_132450 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872211190773899146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132450_aux.witness (by decide +kernel)
