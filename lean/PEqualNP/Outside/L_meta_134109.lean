import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134109_aux

theorem PEqualNP.Outside.L_meta_134109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9814150044254797173 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134109_aux.witness (by decide +kernel)
