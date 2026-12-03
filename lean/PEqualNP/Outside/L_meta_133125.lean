import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133125_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133125_aux

theorem PEqualNP.Outside.L_meta_133125 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419910084406786225 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133125_aux.witness (by decide +kernel)
