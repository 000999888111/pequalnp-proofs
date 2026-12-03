import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131529_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131529_aux

theorem PEqualNP.Outside.L_meta_131529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12650611133092969352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131529_aux.witness (by decide +kernel)
