import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131515_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131515_aux

theorem PEqualNP.Outside.L_meta_131515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13474412738360803332 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131515_aux.witness (by decide +kernel)
