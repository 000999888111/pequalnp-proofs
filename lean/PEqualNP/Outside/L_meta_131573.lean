import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131573_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131573_aux

theorem PEqualNP.Outside.L_meta_131573 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374694208271578999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131573_aux.witness (by decide +kernel)
