import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131451_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131451_aux

theorem PEqualNP.Outside.L_meta_131451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17203752568359014351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131451_aux.witness (by decide +kernel)
