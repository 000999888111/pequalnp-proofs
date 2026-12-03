import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131767_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [8, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131767_aux

theorem PEqualNP.Outside.L_meta_131767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17572999428582326474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131767_aux.witness (by decide +kernel)
