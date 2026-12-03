import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131502_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131502_aux

theorem PEqualNP.Outside.L_meta_131502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216735684873136640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131502_aux.witness (by decide +kernel)
