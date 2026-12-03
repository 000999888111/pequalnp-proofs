import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134534_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134534_aux

theorem PEqualNP.Outside.L_meta_134534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149687373546063109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134534_aux.witness (by decide +kernel)
