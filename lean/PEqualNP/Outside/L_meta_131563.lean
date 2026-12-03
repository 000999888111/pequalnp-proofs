import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131563_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131563_aux

theorem PEqualNP.Outside.L_meta_131563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433045275280102659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131563_aux.witness (by decide +kernel)
