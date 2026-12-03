import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131837_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131837_aux

theorem PEqualNP.Outside.L_meta_131837 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17173858152489222192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131837_aux.witness (by decide +kernel)
