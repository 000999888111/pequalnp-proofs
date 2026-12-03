import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132383_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132383_aux

theorem PEqualNP.Outside.L_meta_132383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318406925985186306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132383_aux.witness (by decide +kernel)
