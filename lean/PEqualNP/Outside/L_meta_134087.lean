import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134087_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134087_aux

theorem PEqualNP.Outside.L_meta_134087 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (787754867658645728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134087_aux.witness (by decide +kernel)
