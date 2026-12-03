import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133071_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133071_aux

theorem PEqualNP.Outside.L_meta_133071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3463827251355054080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133071_aux.witness (by decide +kernel)
