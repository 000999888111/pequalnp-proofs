import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131852_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131852_aux

theorem PEqualNP.Outside.L_meta_131852 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16999893153209892867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131852_aux.witness (by decide +kernel)
