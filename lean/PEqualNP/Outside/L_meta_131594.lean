import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131594_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131594_aux

theorem PEqualNP.Outside.L_meta_131594 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3241642784664846496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131594_aux.witness (by decide +kernel)
