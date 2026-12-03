import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134871_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134871_aux

theorem PEqualNP.Outside.L_meta_134871 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659526917412456584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134871_aux.witness (by decide +kernel)
