import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133014_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133014_aux

theorem PEqualNP.Outside.L_meta_133014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4933482779187866352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133014_aux.witness (by decide +kernel)
