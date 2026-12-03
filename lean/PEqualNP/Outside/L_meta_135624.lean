import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135624_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_135624_aux

theorem PEqualNP.Outside.L_meta_135624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838545054371872819 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135624_aux.witness (by decide +kernel)
