import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131475_aux

theorem PEqualNP.Outside.L_meta_131475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (426416860186718112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131475_aux.witness (by decide +kernel)
