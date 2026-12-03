import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135595_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [16, 10]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135595_aux

theorem PEqualNP.Outside.L_meta_135595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355301070339156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135595_aux.witness (by decide +kernel)
