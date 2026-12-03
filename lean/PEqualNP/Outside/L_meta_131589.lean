import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131589_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131589_aux

theorem PEqualNP.Outside.L_meta_131589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8106268770583735404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131589_aux.witness (by decide +kernel)
