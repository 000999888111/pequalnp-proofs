import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134872_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134872_aux

theorem PEqualNP.Outside.L_meta_134872 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17077545114017177855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134872_aux.witness (by decide +kernel)
