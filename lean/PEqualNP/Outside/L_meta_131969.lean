import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131969_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131969_aux

theorem PEqualNP.Outside.L_meta_131969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148257933470247584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131969_aux.witness (by decide +kernel)
