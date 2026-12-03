import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134457_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_134457_aux

theorem PEqualNP.Outside.L_meta_134457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519401856625803256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134457_aux.witness (by decide +kernel)
