import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135298_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135298_aux

theorem PEqualNP.Outside.L_meta_135298 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915712618876936963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135298_aux.witness (by decide +kernel)
