import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131500_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131500_aux

theorem PEqualNP.Outside.L_meta_131500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650322089734963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131500_aux.witness (by decide +kernel)
