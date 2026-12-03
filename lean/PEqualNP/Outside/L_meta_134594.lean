import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134594_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134594_aux

theorem PEqualNP.Outside.L_meta_134594 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957001707994279424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134594_aux.witness (by decide +kernel)
