import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132128_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132128_aux

theorem PEqualNP.Outside.L_meta_132128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226143634707731729 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132128_aux.witness (by decide +kernel)
