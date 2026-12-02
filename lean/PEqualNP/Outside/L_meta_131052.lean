import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131052_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [9, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131052_aux

theorem PEqualNP.Outside.L_meta_131052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612106864652416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131052_aux.witness (by decide +kernel)
