import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133999_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133999_aux

theorem PEqualNP.Outside.L_meta_133999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12308849954891424482 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133999_aux.witness (by decide +kernel)
