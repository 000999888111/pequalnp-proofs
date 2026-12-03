import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131531_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [8, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131531_aux

theorem PEqualNP.Outside.L_meta_131531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375249189190879432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131531_aux.witness (by decide +kernel)
