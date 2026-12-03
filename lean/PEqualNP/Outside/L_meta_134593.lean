import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134593_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134593_aux

theorem PEqualNP.Outside.L_meta_134593 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152710190789802752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134593_aux.witness (by decide +kernel)
