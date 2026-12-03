import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134086_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134086_aux

theorem PEqualNP.Outside.L_meta_134086 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217204124087715976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134086_aux.witness (by decide +kernel)
