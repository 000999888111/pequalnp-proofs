import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132409_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132409_aux

theorem PEqualNP.Outside.L_meta_132409 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17325348280964022271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132409_aux.witness (by decide +kernel)
