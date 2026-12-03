import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131151_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [9, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131151_aux

theorem PEqualNP.Outside.L_meta_131151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616666410886909952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131151_aux.witness (by decide +kernel)
