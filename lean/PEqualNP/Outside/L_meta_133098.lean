import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133098_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133098_aux

theorem PEqualNP.Outside.L_meta_133098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12172355546433455104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133098_aux.witness (by decide +kernel)
