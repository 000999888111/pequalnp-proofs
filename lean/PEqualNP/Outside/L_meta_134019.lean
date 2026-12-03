import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134019_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134019_aux

theorem PEqualNP.Outside.L_meta_134019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996504327857435104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134019_aux.witness (by decide +kernel)
