import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132398_aux

theorem PEqualNP.Outside.L_meta_132398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13811005691533426828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132398_aux.witness (by decide +kernel)
