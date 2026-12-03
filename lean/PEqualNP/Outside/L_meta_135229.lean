import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135229_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [7, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135229_aux

theorem PEqualNP.Outside.L_meta_135229 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13537186958447856720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135229_aux.witness (by decide +kernel)
