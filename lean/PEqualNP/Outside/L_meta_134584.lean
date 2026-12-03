import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134584_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134584_aux

theorem PEqualNP.Outside.L_meta_134584 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787251290614528204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134584_aux.witness (by decide +kernel)
