import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131660_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131660_aux

theorem PEqualNP.Outside.L_meta_131660 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369332597584883724 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131660_aux.witness (by decide +kernel)
