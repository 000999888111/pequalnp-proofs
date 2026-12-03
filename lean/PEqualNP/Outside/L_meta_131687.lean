import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131687_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131687_aux

theorem PEqualNP.Outside.L_meta_131687 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157382900461914299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131687_aux.witness (by decide +kernel)
