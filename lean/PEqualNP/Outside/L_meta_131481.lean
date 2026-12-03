import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131481_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131481_aux

theorem PEqualNP.Outside.L_meta_131481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170163824509151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131481_aux.witness (by decide +kernel)
