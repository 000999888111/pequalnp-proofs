import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133157_aux

theorem PEqualNP.Outside.L_meta_133157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746839184522865250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133157_aux.witness (by decide +kernel)
