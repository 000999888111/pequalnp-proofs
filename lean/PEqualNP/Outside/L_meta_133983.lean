import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133983_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133983_aux

theorem PEqualNP.Outside.L_meta_133983 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1220161185539482146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133983_aux.witness (by decide +kernel)
