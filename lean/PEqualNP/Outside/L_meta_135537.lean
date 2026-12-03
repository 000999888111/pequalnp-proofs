import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135537_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135537_aux

theorem PEqualNP.Outside.L_meta_135537 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72605013422235872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135537_aux.witness (by decide +kernel)
