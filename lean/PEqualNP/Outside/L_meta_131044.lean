import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131044_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131044_aux

theorem PEqualNP.Outside.L_meta_131044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7272927104027631776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131044_aux.witness (by decide +kernel)
