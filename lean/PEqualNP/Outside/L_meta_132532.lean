import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132532_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132532_aux

theorem PEqualNP.Outside.L_meta_132532 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362520329824680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132532_aux.witness (by decide +kernel)
