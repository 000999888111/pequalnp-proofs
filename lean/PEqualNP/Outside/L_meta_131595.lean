import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131595_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131595_aux

theorem PEqualNP.Outside.L_meta_131595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650592685229043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131595_aux.witness (by decide +kernel)
