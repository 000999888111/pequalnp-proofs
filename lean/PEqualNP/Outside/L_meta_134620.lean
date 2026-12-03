import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134620_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134620_aux

theorem PEqualNP.Outside.L_meta_134620 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (345926978232974016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134620_aux.witness (by decide +kernel)
