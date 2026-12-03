import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132374_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132374_aux

theorem PEqualNP.Outside.L_meta_132374 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459739456700992524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132374_aux.witness (by decide +kernel)
