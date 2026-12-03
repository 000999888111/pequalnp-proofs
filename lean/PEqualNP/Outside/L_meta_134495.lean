import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134495_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134495_aux

theorem PEqualNP.Outside.L_meta_134495 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608401093664190368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134495_aux.witness (by decide +kernel)
