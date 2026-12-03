import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134847_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134847_aux

theorem PEqualNP.Outside.L_meta_134847 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18412403050745496837 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134847_aux.witness (by decide +kernel)
