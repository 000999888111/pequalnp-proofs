import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135319_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135319_aux

theorem PEqualNP.Outside.L_meta_135319 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084522862180958036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135319_aux.witness (by decide +kernel)
