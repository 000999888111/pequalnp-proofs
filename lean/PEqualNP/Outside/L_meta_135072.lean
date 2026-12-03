import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135072_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135072_aux

theorem PEqualNP.Outside.L_meta_135072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57597782133612704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135072_aux.witness (by decide +kernel)
