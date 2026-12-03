import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134024_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134024_aux

theorem PEqualNP.Outside.L_meta_134024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901296511454808584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134024_aux.witness (by decide +kernel)
