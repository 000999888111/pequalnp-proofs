import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135502_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135502_aux

theorem PEqualNP.Outside.L_meta_135502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6903173581930229952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135502_aux.witness (by decide +kernel)
