import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131562_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131562_aux

theorem PEqualNP.Outside.L_meta_131562 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3775406958684598272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131562_aux.witness (by decide +kernel)
