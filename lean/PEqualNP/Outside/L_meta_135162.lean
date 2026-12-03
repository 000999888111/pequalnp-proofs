import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135162_aux

theorem PEqualNP.Outside.L_meta_135162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294953234967179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135162_aux.witness (by decide +kernel)
