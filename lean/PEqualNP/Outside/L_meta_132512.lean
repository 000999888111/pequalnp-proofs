import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132512_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132512_aux

theorem PEqualNP.Outside.L_meta_132512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229458630327688202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132512_aux.witness (by decide +kernel)
