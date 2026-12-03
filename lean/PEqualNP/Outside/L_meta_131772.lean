import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131772_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131772_aux

theorem PEqualNP.Outside.L_meta_131772 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756700999821361151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131772_aux.witness (by decide +kernel)
