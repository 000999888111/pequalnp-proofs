import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132019_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132019_aux

theorem PEqualNP.Outside.L_meta_132019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9172987793625362560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132019_aux.witness (by decide +kernel)
