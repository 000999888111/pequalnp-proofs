import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135606_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135606_aux

theorem PEqualNP.Outside.L_meta_135606 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229630835441510595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135606_aux.witness (by decide +kernel)
