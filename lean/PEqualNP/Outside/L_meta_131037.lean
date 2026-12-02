import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131037_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131037_aux

theorem PEqualNP.Outside.L_meta_131037 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539628424392535790 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131037_aux.witness (by decide +kernel)
