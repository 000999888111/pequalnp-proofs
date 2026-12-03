import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131621_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131621_aux

theorem PEqualNP.Outside.L_meta_131621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8268646303450835592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131621_aux.witness (by decide +kernel)
