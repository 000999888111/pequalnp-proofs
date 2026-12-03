import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133141_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133141_aux

theorem PEqualNP.Outside.L_meta_133141 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298767686512218399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133141_aux.witness (by decide +kernel)
