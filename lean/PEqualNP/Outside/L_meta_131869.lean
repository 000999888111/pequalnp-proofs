import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131869_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131869_aux

theorem PEqualNP.Outside.L_meta_131869 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15628142642345410798 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131869_aux.witness (by decide +kernel)
