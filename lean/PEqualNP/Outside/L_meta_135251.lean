import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135251_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135251_aux

theorem PEqualNP.Outside.L_meta_135251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3892859327933512362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135251_aux.witness (by decide +kernel)
