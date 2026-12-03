import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131882_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131882_aux

theorem PEqualNP.Outside.L_meta_131882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847966112567503616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131882_aux.witness (by decide +kernel)
