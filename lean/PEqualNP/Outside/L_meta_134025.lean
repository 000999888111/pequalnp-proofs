import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134025_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134025_aux

theorem PEqualNP.Outside.L_meta_134025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12285960524893574421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134025_aux.witness (by decide +kernel)
