import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133144_aux

theorem PEqualNP.Outside.L_meta_133144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996654666611885484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133144_aux.witness (by decide +kernel)
