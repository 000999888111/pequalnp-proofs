import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135583_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135583_aux

theorem PEqualNP.Outside.L_meta_135583 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15960907167016616707 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135583_aux.witness (by decide +kernel)
