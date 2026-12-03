import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135592_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135592_aux

theorem PEqualNP.Outside.L_meta_135592 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17267345925377954065 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135592_aux.witness (by decide +kernel)
