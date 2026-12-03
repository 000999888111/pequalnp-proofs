import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134213_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134213_aux

theorem PEqualNP.Outside.L_meta_134213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699963605608297331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134213_aux.witness (by decide +kernel)
