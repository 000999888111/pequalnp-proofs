import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134919_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134919_aux

theorem PEqualNP.Outside.L_meta_134919 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690606089158962862 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134919_aux.witness (by decide +kernel)
