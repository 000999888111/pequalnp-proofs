import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131583_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131583_aux

theorem PEqualNP.Outside.L_meta_131583 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4031551737662470906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131583_aux.witness (by decide +kernel)
