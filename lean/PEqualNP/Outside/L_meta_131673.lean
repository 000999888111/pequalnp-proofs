import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131673_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131673_aux

theorem PEqualNP.Outside.L_meta_131673 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3529751174819936424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131673_aux.witness (by decide +kernel)
