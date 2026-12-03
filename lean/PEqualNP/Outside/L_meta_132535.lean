import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132535_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132535_aux

theorem PEqualNP.Outside.L_meta_132535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361693164156222980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132535_aux.witness (by decide +kernel)
