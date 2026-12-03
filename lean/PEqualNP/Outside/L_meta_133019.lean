import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133019_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133019_aux

theorem PEqualNP.Outside.L_meta_133019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226103839486848750 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133019_aux.witness (by decide +kernel)
