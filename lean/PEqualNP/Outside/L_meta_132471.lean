import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132471_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132471_aux

theorem PEqualNP.Outside.L_meta_132471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8584461371103257772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132471_aux.witness (by decide +kernel)
