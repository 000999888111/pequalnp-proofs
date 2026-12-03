import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131625_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131625_aux

theorem PEqualNP.Outside.L_meta_131625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617233457874140686 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131625_aux.witness (by decide +kernel)
