import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135344_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135344_aux

theorem PEqualNP.Outside.L_meta_135344 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15857417572368580590 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135344_aux.witness (by decide +kernel)
