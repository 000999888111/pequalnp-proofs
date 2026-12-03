import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131644_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131644_aux

theorem PEqualNP.Outside.L_meta_131644 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6142980535622484160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131644_aux.witness (by decide +kernel)
