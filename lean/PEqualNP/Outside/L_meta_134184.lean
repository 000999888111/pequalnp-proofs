import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134184_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134184_aux

theorem PEqualNP.Outside.L_meta_134184 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872268319225815200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134184_aux.witness (by decide +kernel)
