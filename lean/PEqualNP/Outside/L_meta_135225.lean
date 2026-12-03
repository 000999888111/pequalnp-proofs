import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135225_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135225_aux

theorem PEqualNP.Outside.L_meta_135225 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13850680066800331298 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135225_aux.witness (by decide +kernel)
