import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132066_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [9, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132066_aux

theorem PEqualNP.Outside.L_meta_132066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226291993552672848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132066_aux.witness (by decide +kernel)
