import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131092_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131092_aux

theorem PEqualNP.Outside.L_meta_131092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4551519825154670592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131092_aux.witness (by decide +kernel)
