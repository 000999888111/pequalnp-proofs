import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132386_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [8, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132386_aux

theorem PEqualNP.Outside.L_meta_132386 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223513860371962972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132386_aux.witness (by decide +kernel)
