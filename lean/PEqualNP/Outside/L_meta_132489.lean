import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132489_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132489_aux

theorem PEqualNP.Outside.L_meta_132489 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149974931182776400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132489_aux.witness (by decide +kernel)
