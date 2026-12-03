import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132098_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [11, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132098_aux

theorem PEqualNP.Outside.L_meta_132098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770588157257950115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132098_aux.witness (by decide +kernel)
