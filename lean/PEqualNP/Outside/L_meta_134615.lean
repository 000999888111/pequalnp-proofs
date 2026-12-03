import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134615_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134615_aux

theorem PEqualNP.Outside.L_meta_134615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14359621828541178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134615_aux.witness (by decide +kernel)
