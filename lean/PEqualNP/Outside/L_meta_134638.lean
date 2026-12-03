import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134638_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [7, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134638_aux

theorem PEqualNP.Outside.L_meta_134638 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17939931335593754624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134638_aux.witness (by decide +kernel)
