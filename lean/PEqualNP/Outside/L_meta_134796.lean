import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134796_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134796_aux

theorem PEqualNP.Outside.L_meta_134796 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441834960163581743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134796_aux.witness (by decide +kernel)
