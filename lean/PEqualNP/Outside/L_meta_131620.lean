import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131620_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131620_aux

theorem PEqualNP.Outside.L_meta_131620 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16879749698070506224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131620_aux.witness (by decide +kernel)
