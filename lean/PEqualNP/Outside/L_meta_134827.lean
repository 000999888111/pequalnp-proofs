import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134827_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134827_aux

theorem PEqualNP.Outside.L_meta_134827 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392700053533409365 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134827_aux.witness (by decide +kernel)
