import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131080_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131080_aux

theorem PEqualNP.Outside.L_meta_131080 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1247692398405923584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131080_aux.witness (by decide +kernel)
