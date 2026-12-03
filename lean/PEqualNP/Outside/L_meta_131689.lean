import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131689_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131689_aux

theorem PEqualNP.Outside.L_meta_131689 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217113238281606878 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131689_aux.witness (by decide +kernel)
