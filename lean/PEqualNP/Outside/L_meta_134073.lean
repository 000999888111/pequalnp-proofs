import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134073_aux

theorem PEqualNP.Outside.L_meta_134073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223227990088502408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134073_aux.witness (by decide +kernel)
