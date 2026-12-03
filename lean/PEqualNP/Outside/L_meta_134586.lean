import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134586_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134586_aux

theorem PEqualNP.Outside.L_meta_134586 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868138153117543048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134586_aux.witness (by decide +kernel)
