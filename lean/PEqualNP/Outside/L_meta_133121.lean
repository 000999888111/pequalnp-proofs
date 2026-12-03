import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133121_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133121_aux

theorem PEqualNP.Outside.L_meta_133121 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18316232441483755528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133121_aux.witness (by decide +kernel)
