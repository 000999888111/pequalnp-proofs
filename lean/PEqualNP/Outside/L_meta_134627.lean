import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134627_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134627_aux

theorem PEqualNP.Outside.L_meta_134627 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216152036622467328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134627_aux.witness (by decide +kernel)
