import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133101_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133101_aux

theorem PEqualNP.Outside.L_meta_133101 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18361174597632494339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133101_aux.witness (by decide +kernel)
