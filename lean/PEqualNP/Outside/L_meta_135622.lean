import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135622_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135622_aux

theorem PEqualNP.Outside.L_meta_135622 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17470151742283841535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135622_aux.witness (by decide +kernel)
