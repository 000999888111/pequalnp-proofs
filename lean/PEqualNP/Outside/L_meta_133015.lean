import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133015_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133015_aux

theorem PEqualNP.Outside.L_meta_133015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12804209488532975631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133015_aux.witness (by decide +kernel)
