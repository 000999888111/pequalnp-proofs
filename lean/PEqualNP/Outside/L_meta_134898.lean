import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134898_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134898_aux

theorem PEqualNP.Outside.L_meta_134898 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216739040786566348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134898_aux.witness (by decide +kernel)
