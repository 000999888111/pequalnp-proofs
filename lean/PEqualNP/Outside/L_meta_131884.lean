import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131884_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131884_aux

theorem PEqualNP.Outside.L_meta_131884 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3372332781736550592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131884_aux.witness (by decide +kernel)
