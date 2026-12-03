import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132963_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132963_aux

theorem PEqualNP.Outside.L_meta_132963 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374311181108423423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132963_aux.witness (by decide +kernel)
