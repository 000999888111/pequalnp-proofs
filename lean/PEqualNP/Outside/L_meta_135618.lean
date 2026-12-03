import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135618_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135618_aux

theorem PEqualNP.Outside.L_meta_135618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16205640308617248529 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135618_aux.witness (by decide +kernel)
