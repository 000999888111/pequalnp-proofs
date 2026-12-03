import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132284_aux

theorem PEqualNP.Outside.L_meta_132284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361764884972452410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132284_aux.witness (by decide +kernel)
