import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135213_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135213_aux

theorem PEqualNP.Outside.L_meta_135213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149477360585407536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135213_aux.witness (by decide +kernel)
