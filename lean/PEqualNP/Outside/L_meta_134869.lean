import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134869_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [3, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134869_aux

theorem PEqualNP.Outside.L_meta_134869 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17097313800023964912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134869_aux.witness (by decide +kernel)
