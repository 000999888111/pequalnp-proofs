import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135576_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [9, 9]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_135576_aux

theorem PEqualNP.Outside.L_meta_135576 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411722151872739829 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135576_aux.witness (by decide +kernel)
