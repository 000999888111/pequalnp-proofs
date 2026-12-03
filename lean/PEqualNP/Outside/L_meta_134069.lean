import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134069_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134069_aux

theorem PEqualNP.Outside.L_meta_134069 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18386639798567370746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134069_aux.witness (by decide +kernel)
