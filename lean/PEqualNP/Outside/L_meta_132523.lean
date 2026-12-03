import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132523_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132523_aux

theorem PEqualNP.Outside.L_meta_132523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17822986007525977668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132523_aux.witness (by decide +kernel)
