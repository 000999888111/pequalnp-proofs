import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135292_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135292_aux

theorem PEqualNP.Outside.L_meta_135292 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17712082314793649413 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135292_aux.witness (by decide +kernel)
