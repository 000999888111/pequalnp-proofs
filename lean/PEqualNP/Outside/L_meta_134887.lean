import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134887_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134887_aux

theorem PEqualNP.Outside.L_meta_134887 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249879225192681228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134887_aux.witness (by decide +kernel)
