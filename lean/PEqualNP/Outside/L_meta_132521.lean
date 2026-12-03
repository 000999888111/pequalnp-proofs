import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132521_aux

theorem PEqualNP.Outside.L_meta_132521 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229622083898048767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132521_aux.witness (by decide +kernel)
