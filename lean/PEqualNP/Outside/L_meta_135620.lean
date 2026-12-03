import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135620_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135620_aux

theorem PEqualNP.Outside.L_meta_135620 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422762114226634997 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135620_aux.witness (by decide +kernel)
