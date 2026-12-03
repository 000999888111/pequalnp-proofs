import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132384_aux

theorem PEqualNP.Outside.L_meta_132384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3471990319890493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132384_aux.witness (by decide +kernel)
