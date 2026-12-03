import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135500_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [15, 3]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135500_aux

theorem PEqualNP.Outside.L_meta_135500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3744733745165399808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135500_aux.witness (by decide +kernel)
