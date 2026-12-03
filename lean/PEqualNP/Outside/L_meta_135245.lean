import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135245_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135245_aux

theorem PEqualNP.Outside.L_meta_135245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427510021879603376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135245_aux.witness (by decide +kernel)
