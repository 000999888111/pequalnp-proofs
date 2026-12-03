import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131789_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131789_aux

theorem PEqualNP.Outside.L_meta_131789 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259558680372119415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131789_aux.witness (by decide +kernel)
