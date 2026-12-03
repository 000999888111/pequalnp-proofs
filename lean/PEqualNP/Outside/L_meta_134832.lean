import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134832_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134832_aux

theorem PEqualNP.Outside.L_meta_134832 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630677837175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134832_aux.witness (by decide +kernel)
