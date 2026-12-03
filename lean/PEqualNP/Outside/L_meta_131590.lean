import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131590_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131590_aux

theorem PEqualNP.Outside.L_meta_131590 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17831148906406543119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131590_aux.witness (by decide +kernel)
