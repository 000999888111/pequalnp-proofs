import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133166_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133166_aux

theorem PEqualNP.Outside.L_meta_133166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18367070050669880805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133166_aux.witness (by decide +kernel)
