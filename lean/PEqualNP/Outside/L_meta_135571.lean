import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135571_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135571_aux

theorem PEqualNP.Outside.L_meta_135571 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374948970809781179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135571_aux.witness (by decide +kernel)
