import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131831_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131831_aux

theorem PEqualNP.Outside.L_meta_131831 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771675423934222215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131831_aux.witness (by decide +kernel)
