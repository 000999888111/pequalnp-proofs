import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132045_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132045_aux

theorem PEqualNP.Outside.L_meta_132045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16145947941516978715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132045_aux.witness (by decide +kernel)
