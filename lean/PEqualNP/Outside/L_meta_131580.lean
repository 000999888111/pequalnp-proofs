import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131580_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131580_aux

theorem PEqualNP.Outside.L_meta_131580 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14265082493923721394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131580_aux.witness (by decide +kernel)
