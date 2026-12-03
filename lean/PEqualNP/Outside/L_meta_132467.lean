import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132467_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132467_aux

theorem PEqualNP.Outside.L_meta_132467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845557530556236366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132467_aux.witness (by decide +kernel)
