import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134868_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134868_aux

theorem PEqualNP.Outside.L_meta_134868 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226080950480076014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134868_aux.witness (by decide +kernel)
