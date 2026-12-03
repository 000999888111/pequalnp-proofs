import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134825_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134825_aux

theorem PEqualNP.Outside.L_meta_134825 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362995602722717713 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134825_aux.witness (by decide +kernel)
