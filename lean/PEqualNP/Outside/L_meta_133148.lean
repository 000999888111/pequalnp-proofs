import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133148_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133148_aux

theorem PEqualNP.Outside.L_meta_133148 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6661765528999362560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133148_aux.witness (by decide +kernel)
