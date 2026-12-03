import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 10]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132361_aux

theorem PEqualNP.Outside.L_meta_132361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365599780517279350 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132361_aux.witness (by decide +kernel)
