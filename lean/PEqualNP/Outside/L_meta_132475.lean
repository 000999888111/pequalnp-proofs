import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132475_aux

theorem PEqualNP.Outside.L_meta_132475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838266817403456499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132475_aux.witness (by decide +kernel)
