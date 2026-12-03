import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131832_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_131832_aux

theorem PEqualNP.Outside.L_meta_131832 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269438556848213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131832_aux.witness (by decide +kernel)
