import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135544_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135544_aux

theorem PEqualNP.Outside.L_meta_135544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216958926708187367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135544_aux.witness (by decide +kernel)
