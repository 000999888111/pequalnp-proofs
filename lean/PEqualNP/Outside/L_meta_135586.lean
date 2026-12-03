import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135586_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135586_aux

theorem PEqualNP.Outside.L_meta_135586 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1232598302363197600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135586_aux.witness (by decide +kernel)
