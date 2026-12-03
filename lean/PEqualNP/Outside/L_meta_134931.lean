import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134931_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134931_aux

theorem PEqualNP.Outside.L_meta_134931 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9875006103049207807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134931_aux.witness (by decide +kernel)
