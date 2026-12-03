import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134612_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134612_aux

theorem PEqualNP.Outside.L_meta_134612 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365823013232102485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134612_aux.witness (by decide +kernel)
