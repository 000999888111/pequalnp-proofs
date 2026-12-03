import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134085_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134085_aux

theorem PEqualNP.Outside.L_meta_134085 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1011636462328409824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134085_aux.witness (by decide +kernel)
