import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132079_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132079_aux

theorem PEqualNP.Outside.L_meta_132079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62954226168340608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132079_aux.witness (by decide +kernel)
