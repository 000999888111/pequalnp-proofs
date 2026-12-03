import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133076_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133076_aux

theorem PEqualNP.Outside.L_meta_133076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1297017923976675328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133076_aux.witness (by decide +kernel)
