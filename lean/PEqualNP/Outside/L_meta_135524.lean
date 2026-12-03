import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135524_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 9]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135524_aux

theorem PEqualNP.Outside.L_meta_135524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3386406680076938752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135524_aux.witness (by decide +kernel)
