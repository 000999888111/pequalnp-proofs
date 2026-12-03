import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135495_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135495_aux

theorem PEqualNP.Outside.L_meta_135495 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150472160910573552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135495_aux.witness (by decide +kernel)
