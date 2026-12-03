import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134830_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [8, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134830_aux

theorem PEqualNP.Outside.L_meta_134830 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18382297418547333144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134830_aux.witness (by decide +kernel)
