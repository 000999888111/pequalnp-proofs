import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134078_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134078_aux

theorem PEqualNP.Outside.L_meta_134078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17123160376567267327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134078_aux.witness (by decide +kernel)
