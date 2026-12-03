import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134185_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134185_aux

theorem PEqualNP.Outside.L_meta_134185 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083960110603750604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134185_aux.witness (by decide +kernel)
