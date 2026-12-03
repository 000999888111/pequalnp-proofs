import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133135_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133135_aux

theorem PEqualNP.Outside.L_meta_133135 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24206027301907136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133135_aux.witness (by decide +kernel)
