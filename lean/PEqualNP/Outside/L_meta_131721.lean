import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131721_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131721_aux

theorem PEqualNP.Outside.L_meta_131721 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084522863243733640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131721_aux.witness (by decide +kernel)
