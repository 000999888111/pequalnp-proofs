import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135128_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135128_aux

theorem PEqualNP.Outside.L_meta_135128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (768567421600953974 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135128_aux.witness (by decide +kernel)
