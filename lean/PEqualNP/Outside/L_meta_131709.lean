import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131709_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131709_aux

theorem PEqualNP.Outside.L_meta_131709 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297866053329142788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131709_aux.witness (by decide +kernel)
