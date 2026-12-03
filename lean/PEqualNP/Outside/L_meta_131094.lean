import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131094_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_131094_aux

theorem PEqualNP.Outside.L_meta_131094 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144313883609067692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131094_aux.witness (by decide +kernel)
