import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132355_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132355_aux

theorem PEqualNP.Outside.L_meta_132355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4882029470951473136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132355_aux.witness (by decide +kernel)
