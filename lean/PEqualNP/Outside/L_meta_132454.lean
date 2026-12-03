import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132454_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132454_aux

theorem PEqualNP.Outside.L_meta_132454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787232088978374732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132454_aux.witness (by decide +kernel)
