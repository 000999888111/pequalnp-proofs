import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134616_aux

theorem PEqualNP.Outside.L_meta_134616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394370362030681834 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134616_aux.witness (by decide +kernel)
