import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134098_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134098_aux

theorem PEqualNP.Outside.L_meta_134098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221482392002952136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134098_aux.witness (by decide +kernel)
