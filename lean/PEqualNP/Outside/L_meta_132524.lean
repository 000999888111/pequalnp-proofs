import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132524_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132524_aux

theorem PEqualNP.Outside.L_meta_132524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189034468481309 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132524_aux.witness (by decide +kernel)
