import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131173_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131173_aux

theorem PEqualNP.Outside.L_meta_131173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13902064553047293678 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131173_aux.witness (by decide +kernel)
