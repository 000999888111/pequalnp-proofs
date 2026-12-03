import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132473_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132473_aux

theorem PEqualNP.Outside.L_meta_132473 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401531446894021706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132473_aux.witness (by decide +kernel)
