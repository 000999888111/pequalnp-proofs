import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131737_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131737_aux

theorem PEqualNP.Outside.L_meta_131737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373836492319335685 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131737_aux.witness (by decide +kernel)
