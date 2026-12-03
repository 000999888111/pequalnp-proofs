import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135327_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_135327_aux

theorem PEqualNP.Outside.L_meta_135327 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18436892435831106472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135327_aux.witness (by decide +kernel)
