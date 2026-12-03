import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132048_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132048_aux

theorem PEqualNP.Outside.L_meta_132048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249940595963629343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132048_aux.witness (by decide +kernel)
