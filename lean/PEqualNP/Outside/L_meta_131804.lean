import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131804_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_131804_aux

theorem PEqualNP.Outside.L_meta_131804 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446647572784259123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131804_aux.witness (by decide +kernel)
