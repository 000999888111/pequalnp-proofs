import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131735_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131735_aux

theorem PEqualNP.Outside.L_meta_131735 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098597050448891968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131735_aux.witness (by decide +kernel)
