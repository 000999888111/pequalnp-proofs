import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131686_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131686_aux

theorem PEqualNP.Outside.L_meta_131686 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2300846605301624576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131686_aux.witness (by decide +kernel)
