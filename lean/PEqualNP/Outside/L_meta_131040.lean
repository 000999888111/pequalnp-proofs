import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131040_aux

theorem PEqualNP.Outside.L_meta_131040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497310791714103050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131040_aux.witness (by decide +kernel)
