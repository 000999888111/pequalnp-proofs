import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131833_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131833_aux

theorem PEqualNP.Outside.L_meta_131833 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17555881295540802816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131833_aux.witness (by decide +kernel)
