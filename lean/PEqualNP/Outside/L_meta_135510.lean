import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135510_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [14, 1]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135510_aux

theorem PEqualNP.Outside.L_meta_135510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920371757257703445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135510_aux.witness (by decide +kernel)
