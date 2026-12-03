import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134298_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134298_aux

theorem PEqualNP.Outside.L_meta_134298 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362866251565297 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134298_aux.witness (by decide +kernel)
