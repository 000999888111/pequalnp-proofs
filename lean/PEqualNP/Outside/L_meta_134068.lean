import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134068_aux

theorem PEqualNP.Outside.L_meta_134068 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297922308755996672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134068_aux.witness (by decide +kernel)
