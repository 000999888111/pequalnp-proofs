import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135117_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135117_aux

theorem PEqualNP.Outside.L_meta_135117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617298735953869448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135117_aux.witness (by decide +kernel)
