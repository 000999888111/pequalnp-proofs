import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134797_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134797_aux

theorem PEqualNP.Outside.L_meta_134797 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18412972578450179515 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134797_aux.witness (by decide +kernel)
