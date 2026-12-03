import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135564_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135564_aux

theorem PEqualNP.Outside.L_meta_135564 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3963210479738744558 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135564_aux.witness (by decide +kernel)
