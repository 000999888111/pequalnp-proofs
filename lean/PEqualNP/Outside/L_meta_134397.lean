import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134397_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134397_aux

theorem PEqualNP.Outside.L_meta_134397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17050664063486420196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134397_aux.witness (by decide +kernel)
