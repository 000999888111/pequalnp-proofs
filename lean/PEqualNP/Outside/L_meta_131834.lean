import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131834_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131834_aux

theorem PEqualNP.Outside.L_meta_131834 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14603726341296675603 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131834_aux.witness (by decide +kernel)
