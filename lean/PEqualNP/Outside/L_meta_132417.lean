import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132417_aux

theorem PEqualNP.Outside.L_meta_132417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13378147201069922544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132417_aux.witness (by decide +kernel)
