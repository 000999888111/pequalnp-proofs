import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135616_aux

theorem PEqualNP.Outside.L_meta_135616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428712774447939391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135616_aux.witness (by decide +kernel)
