import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132539_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [13, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132539_aux

theorem PEqualNP.Outside.L_meta_132539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2859547719912861568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132539_aux.witness (by decide +kernel)
