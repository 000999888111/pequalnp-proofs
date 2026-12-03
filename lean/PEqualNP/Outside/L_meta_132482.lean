import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132482_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132482_aux

theorem PEqualNP.Outside.L_meta_132482 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3179589852888886496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132482_aux.witness (by decide +kernel)
