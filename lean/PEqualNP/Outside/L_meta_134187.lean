import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134187_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134187_aux

theorem PEqualNP.Outside.L_meta_134187 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574430964975141887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134187_aux.witness (by decide +kernel)
