import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135570_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_135570_aux

theorem PEqualNP.Outside.L_meta_135570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8584554829516339240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135570_aux.witness (by decide +kernel)
