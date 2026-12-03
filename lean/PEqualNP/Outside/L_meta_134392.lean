import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134392_aux

theorem PEqualNP.Outside.L_meta_134392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230381219662831616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134392_aux.witness (by decide +kernel)
