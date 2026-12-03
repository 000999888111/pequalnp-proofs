import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131123_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131123_aux

theorem PEqualNP.Outside.L_meta_131123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17359870163510030319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131123_aux.witness (by decide +kernel)
