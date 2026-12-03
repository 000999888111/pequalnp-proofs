import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134355_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134355_aux

theorem PEqualNP.Outside.L_meta_134355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18066974518155461009 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134355_aux.witness (by decide +kernel)
