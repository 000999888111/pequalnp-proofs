import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132051_aux

theorem PEqualNP.Outside.L_meta_132051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192543991393705008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132051_aux.witness (by decide +kernel)
