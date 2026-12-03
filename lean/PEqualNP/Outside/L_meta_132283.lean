import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132283_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132283_aux

theorem PEqualNP.Outside.L_meta_132283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9765905672234858240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132283_aux.witness (by decide +kernel)
