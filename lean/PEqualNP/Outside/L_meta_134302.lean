import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134302_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134302_aux

theorem PEqualNP.Outside.L_meta_134302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16207059829665807291 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134302_aux.witness (by decide +kernel)
