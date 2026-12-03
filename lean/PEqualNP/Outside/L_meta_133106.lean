import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133106_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [6, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133106_aux

theorem PEqualNP.Outside.L_meta_133106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216213932329078286 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133106_aux.witness (by decide +kernel)
