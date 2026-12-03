import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134003_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134003_aux

theorem PEqualNP.Outside.L_meta_134003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432069591087119408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134003_aux.witness (by decide +kernel)
