import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131655_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131655_aux

theorem PEqualNP.Outside.L_meta_131655 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6800152789739305706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131655_aux.witness (by decide +kernel)
