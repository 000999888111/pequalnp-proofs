import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134631_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [7, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134631_aux

theorem PEqualNP.Outside.L_meta_134631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18269128969480237311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134631_aux.witness (by decide +kernel)
