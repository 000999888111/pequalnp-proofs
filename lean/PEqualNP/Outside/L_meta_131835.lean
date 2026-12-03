import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131835_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 11]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_131835_aux

theorem PEqualNP.Outside.L_meta_131835 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321754038222949123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131835_aux.witness (by decide +kernel)
