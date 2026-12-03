import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134905_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134905_aux

theorem PEqualNP.Outside.L_meta_134905 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16498317479160823903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134905_aux.witness (by decide +kernel)
