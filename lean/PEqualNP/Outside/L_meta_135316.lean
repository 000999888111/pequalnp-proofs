import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135316_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135316_aux

theorem PEqualNP.Outside.L_meta_135316 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17853892648067137536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135316_aux.witness (by decide +kernel)
