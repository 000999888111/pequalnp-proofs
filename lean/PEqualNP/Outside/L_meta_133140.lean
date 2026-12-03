import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133140_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133140_aux

theorem PEqualNP.Outside.L_meta_133140 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438586805531181043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133140_aux.witness (by decide +kernel)
