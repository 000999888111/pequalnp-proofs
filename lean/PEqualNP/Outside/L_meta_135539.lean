import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135539_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135539_aux

theorem PEqualNP.Outside.L_meta_135539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12387717997602062528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135539_aux.witness (by decide +kernel)
