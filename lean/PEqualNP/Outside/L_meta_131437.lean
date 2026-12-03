import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131437_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131437_aux

theorem PEqualNP.Outside.L_meta_131437 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (376050564677895428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131437_aux.witness (by decide +kernel)
