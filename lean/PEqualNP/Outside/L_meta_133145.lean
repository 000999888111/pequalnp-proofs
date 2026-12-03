import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133145_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133145_aux

theorem PEqualNP.Outside.L_meta_133145 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17714892368143253552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133145_aux.witness (by decide +kernel)
