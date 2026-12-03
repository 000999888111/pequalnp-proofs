import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135240_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135240_aux

theorem PEqualNP.Outside.L_meta_135240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12727242009197211808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135240_aux.witness (by decide +kernel)
