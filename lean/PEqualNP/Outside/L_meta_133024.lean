import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133024_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133024_aux

theorem PEqualNP.Outside.L_meta_133024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13814815017426507088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133024_aux.witness (by decide +kernel)
