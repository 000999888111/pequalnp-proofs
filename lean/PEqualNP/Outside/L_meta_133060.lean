import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133060_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133060_aux

theorem PEqualNP.Outside.L_meta_133060 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3323074368658319872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133060_aux.witness (by decide +kernel)
