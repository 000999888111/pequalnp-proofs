import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132544_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [9, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132544_aux

theorem PEqualNP.Outside.L_meta_132544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961072112545535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132544_aux.witness (by decide +kernel)
