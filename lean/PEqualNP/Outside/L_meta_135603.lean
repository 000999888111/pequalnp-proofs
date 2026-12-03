import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135603_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135603_aux

theorem PEqualNP.Outside.L_meta_135603 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829734573651131136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135603_aux.witness (by decide +kernel)
