import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131971_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_131971_aux

theorem PEqualNP.Outside.L_meta_131971 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389301695034138709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131971_aux.witness (by decide +kernel)
