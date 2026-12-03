import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134189_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134189_aux

theorem PEqualNP.Outside.L_meta_134189 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083132206493781072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134189_aux.witness (by decide +kernel)
