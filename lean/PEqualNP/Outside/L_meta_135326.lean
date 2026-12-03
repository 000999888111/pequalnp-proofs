import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135326_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135326_aux

theorem PEqualNP.Outside.L_meta_135326 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14714254163647958812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135326_aux.witness (by decide +kernel)
