import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134568_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134568_aux

theorem PEqualNP.Outside.L_meta_134568 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18021745560734403596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134568_aux.witness (by decide +kernel)
