import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134283_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134283_aux

theorem PEqualNP.Outside.L_meta_134283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (303720546217265288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134283_aux.witness (by decide +kernel)
