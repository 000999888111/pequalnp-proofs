import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134844_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134844_aux

theorem PEqualNP.Outside.L_meta_134844 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (791165446043794176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134844_aux.witness (by decide +kernel)
