import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133124_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133124_aux

theorem PEqualNP.Outside.L_meta_133124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11596403920155246572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133124_aux.witness (by decide +kernel)
