import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133162_aux

theorem PEqualNP.Outside.L_meta_133162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973061017008406456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133162_aux.witness (by decide +kernel)
