import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134621_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134621_aux

theorem PEqualNP.Outside.L_meta_134621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1076057726200553472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134621_aux.witness (by decide +kernel)
