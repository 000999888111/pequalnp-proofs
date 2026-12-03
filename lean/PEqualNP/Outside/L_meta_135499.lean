import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135499_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [15, 8]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135499_aux

theorem PEqualNP.Outside.L_meta_135499 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927622796178112277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135499_aux.witness (by decide +kernel)
