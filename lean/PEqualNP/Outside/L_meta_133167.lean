import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133167_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133167_aux

theorem PEqualNP.Outside.L_meta_133167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6913975405856751520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133167_aux.witness (by decide +kernel)
