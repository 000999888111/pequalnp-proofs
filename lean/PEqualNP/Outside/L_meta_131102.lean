import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131102_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131102_aux

theorem PEqualNP.Outside.L_meta_131102 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11553317358274997484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131102_aux.witness (by decide +kernel)
