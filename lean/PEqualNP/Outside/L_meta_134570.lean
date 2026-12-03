import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134570_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.or, [17, 10]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134570_aux

theorem PEqualNP.Outside.L_meta_134570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650592148366323 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134570_aux.witness (by decide +kernel)
