import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134885_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134885_aux

theorem PEqualNP.Outside.L_meta_134885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18134587958537945139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134885_aux.witness (by decide +kernel)
