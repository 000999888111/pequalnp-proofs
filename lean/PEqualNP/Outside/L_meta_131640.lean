import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131640_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131640_aux

theorem PEqualNP.Outside.L_meta_131640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (579144218057878186 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131640_aux.witness (by decide +kernel)
