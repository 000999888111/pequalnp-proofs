import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131109_aux

theorem PEqualNP.Outside.L_meta_131109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527687014446395557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131109_aux.witness (by decide +kernel)
