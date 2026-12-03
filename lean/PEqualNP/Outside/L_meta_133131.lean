import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133131_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133131_aux

theorem PEqualNP.Outside.L_meta_133131 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546749549379253732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133131_aux.witness (by decide +kernel)
