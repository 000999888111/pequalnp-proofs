import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135557_aux

theorem PEqualNP.Outside.L_meta_135557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12307474445921222228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135557_aux.witness (by decide +kernel)
