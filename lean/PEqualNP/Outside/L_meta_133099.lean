import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133099_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133099_aux

theorem PEqualNP.Outside.L_meta_133099 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756851035931301120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133099_aux.witness (by decide +kernel)
