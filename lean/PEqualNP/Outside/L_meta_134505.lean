import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134505_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134505_aux

theorem PEqualNP.Outside.L_meta_134505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6297826609022635980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134505_aux.witness (by decide +kernel)
