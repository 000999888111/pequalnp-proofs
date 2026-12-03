import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135244_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.and, [16, 6]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135244_aux

theorem PEqualNP.Outside.L_meta_135244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16095828092831989332 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135244_aux.witness (by decide +kernel)
