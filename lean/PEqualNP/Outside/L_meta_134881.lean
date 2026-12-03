import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134881_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134881_aux

theorem PEqualNP.Outside.L_meta_134881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4391022833654876160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134881_aux.witness (by decide +kernel)
