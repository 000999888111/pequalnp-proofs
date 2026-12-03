import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135602_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135602_aux

theorem PEqualNP.Outside.L_meta_135602 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546603377245095373 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135602_aux.witness (by decide +kernel)
