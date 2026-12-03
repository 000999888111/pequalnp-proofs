import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132530_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132530_aux

theorem PEqualNP.Outside.L_meta_132530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13812046577201856324 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132530_aux.witness (by decide +kernel)
