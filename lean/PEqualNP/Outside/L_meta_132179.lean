import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132179_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132179_aux

theorem PEqualNP.Outside.L_meta_132179 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1238584180920571084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132179_aux.witness (by decide +kernel)
