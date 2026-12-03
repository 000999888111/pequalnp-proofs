import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134860_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134860_aux

theorem PEqualNP.Outside.L_meta_134860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974340718572845875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134860_aux.witness (by decide +kernel)
