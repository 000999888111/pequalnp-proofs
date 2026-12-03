import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134632_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134632_aux

theorem PEqualNP.Outside.L_meta_134632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321831677790769296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134632_aux.witness (by decide +kernel)
