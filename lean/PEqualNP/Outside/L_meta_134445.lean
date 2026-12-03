import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134445_aux

theorem PEqualNP.Outside.L_meta_134445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (287381175284837288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134445_aux.witness (by decide +kernel)
