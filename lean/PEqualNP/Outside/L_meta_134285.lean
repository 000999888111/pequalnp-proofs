import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134285_aux

theorem PEqualNP.Outside.L_meta_134285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17538986235297988590 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134285_aux.witness (by decide +kernel)
