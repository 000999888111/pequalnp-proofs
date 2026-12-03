import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135288_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [8, 16]⟩,
    ⟨.or, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135288_aux

theorem PEqualNP.Outside.L_meta_135288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13513331061567287536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135288_aux.witness (by decide +kernel)
