import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132481_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132481_aux

theorem PEqualNP.Outside.L_meta_132481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17917673359064718556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132481_aux.witness (by decide +kernel)
