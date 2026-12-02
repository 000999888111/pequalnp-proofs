import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131064_aux

theorem PEqualNP.Outside.L_meta_131064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18418590646284278299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131064_aux.witness (by decide +kernel)
