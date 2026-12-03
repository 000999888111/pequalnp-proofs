import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135168_aux

theorem PEqualNP.Outside.L_meta_135168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8357081088899678208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135168_aux.witness (by decide +kernel)
