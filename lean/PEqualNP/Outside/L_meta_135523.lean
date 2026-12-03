import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135523_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135523_aux

theorem PEqualNP.Outside.L_meta_135523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15042298641853184512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135523_aux.witness (by decide +kernel)
