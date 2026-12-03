import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133068_aux

theorem PEqualNP.Outside.L_meta_133068 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446517814815961654 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133068_aux.witness (by decide +kernel)
