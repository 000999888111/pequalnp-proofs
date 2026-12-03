import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135567_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135567_aux

theorem PEqualNP.Outside.L_meta_135567 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442465624589389007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135567_aux.witness (by decide +kernel)
