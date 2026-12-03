import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131836_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131836_aux

theorem PEqualNP.Outside.L_meta_131836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223385357899074589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131836_aux.witness (by decide +kernel)
