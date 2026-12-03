import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134588_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134588_aux

theorem PEqualNP.Outside.L_meta_134588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17077628894673620087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134588_aux.witness (by decide +kernel)
