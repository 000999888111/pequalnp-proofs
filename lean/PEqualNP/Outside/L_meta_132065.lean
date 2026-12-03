import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132065_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132065_aux

theorem PEqualNP.Outside.L_meta_132065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229573463268029562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132065_aux.witness (by decide +kernel)
