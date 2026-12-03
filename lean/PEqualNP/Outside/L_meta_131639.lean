import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131639_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131639_aux

theorem PEqualNP.Outside.L_meta_131639 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17000809099199189469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131639_aux.witness (by decide +kernel)
