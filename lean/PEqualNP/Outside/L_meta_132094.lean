import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132094_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132094_aux

theorem PEqualNP.Outside.L_meta_132094 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948468104055160814 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132094_aux.witness (by decide +kernel)
