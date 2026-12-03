import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132394_aux

theorem PEqualNP.Outside.L_meta_132394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18254756217207442447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132394_aux.witness (by decide +kernel)
