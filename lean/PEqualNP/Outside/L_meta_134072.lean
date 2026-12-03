import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134072_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134072_aux

theorem PEqualNP.Outside.L_meta_134072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3748134039799204864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134072_aux.witness (by decide +kernel)
