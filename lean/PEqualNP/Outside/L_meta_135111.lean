import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135111_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135111_aux

theorem PEqualNP.Outside.L_meta_135111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17332244488890373631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135111_aux.witness (by decide +kernel)
