import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134212_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134212_aux

theorem PEqualNP.Outside.L_meta_134212 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379750903006490844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134212_aux.witness (by decide +kernel)
