import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135608_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135608_aux

theorem PEqualNP.Outside.L_meta_135608 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1369678136303873742 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135608_aux.witness (by decide +kernel)
