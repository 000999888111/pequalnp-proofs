import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134031_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134031_aux

theorem PEqualNP.Outside.L_meta_134031 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17873063994784870897 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134031_aux.witness (by decide +kernel)
