import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132239_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [13, 3]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_132239_aux

theorem PEqualNP.Outside.L_meta_132239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (255301699454413312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132239_aux.witness (by decide +kernel)
