import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131769_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131769_aux

theorem PEqualNP.Outside.L_meta_131769 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18416344310767415507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131769_aux.witness (by decide +kernel)
