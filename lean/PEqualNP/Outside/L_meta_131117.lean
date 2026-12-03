import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131117_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131117_aux

theorem PEqualNP.Outside.L_meta_131117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14983151432795574352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131117_aux.witness (by decide +kernel)
