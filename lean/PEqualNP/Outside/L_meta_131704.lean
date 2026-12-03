import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131704_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131704_aux

theorem PEqualNP.Outside.L_meta_131704 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1061176124228765760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131704_aux.witness (by decide +kernel)
