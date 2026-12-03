import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134823_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134823_aux

theorem PEqualNP.Outside.L_meta_134823 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003950049643613 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134823_aux.witness (by decide +kernel)
