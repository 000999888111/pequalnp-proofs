import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134538_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134538_aux

theorem PEqualNP.Outside.L_meta_134538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974398967772737621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134538_aux.witness (by decide +kernel)
