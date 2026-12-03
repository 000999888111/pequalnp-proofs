import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134233_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134233_aux

theorem PEqualNP.Outside.L_meta_134233 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (283730023519638612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134233_aux.witness (by decide +kernel)
