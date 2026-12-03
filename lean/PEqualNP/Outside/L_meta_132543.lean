import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132543_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132543_aux

theorem PEqualNP.Outside.L_meta_132543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18207191964152799392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132543_aux.witness (by decide +kernel)
