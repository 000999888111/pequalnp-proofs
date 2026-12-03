import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135617_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_135617_aux

theorem PEqualNP.Outside.L_meta_135617 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688485624239663780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135617_aux.witness (by decide +kernel)
