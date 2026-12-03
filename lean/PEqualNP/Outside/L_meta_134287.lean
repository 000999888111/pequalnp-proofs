import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134287_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134287_aux

theorem PEqualNP.Outside.L_meta_134287 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1138301144074815568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134287_aux.witness (by decide +kernel)
