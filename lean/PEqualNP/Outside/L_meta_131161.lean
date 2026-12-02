import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131161_aux

theorem PEqualNP.Outside.L_meta_131161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8391407065084199116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131161_aux.witness (by decide +kernel)
