import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131672_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131672_aux

theorem PEqualNP.Outside.L_meta_131672 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18037180394055528448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131672_aux.witness (by decide +kernel)
