import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134040_aux

theorem PEqualNP.Outside.L_meta_134040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301838526577979692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134040_aux.witness (by decide +kernel)
