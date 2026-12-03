import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134008_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134008_aux

theorem PEqualNP.Outside.L_meta_134008 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9227734965566601087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134008_aux.witness (by decide +kernel)
