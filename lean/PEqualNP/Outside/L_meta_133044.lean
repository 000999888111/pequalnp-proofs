import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133044_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133044_aux

theorem PEqualNP.Outside.L_meta_133044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378627493546164292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133044_aux.witness (by decide +kernel)
