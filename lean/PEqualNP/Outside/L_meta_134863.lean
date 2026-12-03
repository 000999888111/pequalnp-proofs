import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134863_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134863_aux

theorem PEqualNP.Outside.L_meta_134863 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9182557797173218944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134863_aux.witness (by decide +kernel)
