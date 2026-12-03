import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131770_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131770_aux

theorem PEqualNP.Outside.L_meta_131770 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22041145105993340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131770_aux.witness (by decide +kernel)
