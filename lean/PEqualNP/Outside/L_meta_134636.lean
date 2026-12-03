import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134636_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134636_aux

theorem PEqualNP.Outside.L_meta_134636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973566924438096811 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134636_aux.witness (by decide +kernel)
