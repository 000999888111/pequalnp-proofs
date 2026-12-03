import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132370_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132370_aux

theorem PEqualNP.Outside.L_meta_132370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14978145527065742588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132370_aux.witness (by decide +kernel)
