import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133008_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133008_aux

theorem PEqualNP.Outside.L_meta_133008 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13883471389436609283 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133008_aux.witness (by decide +kernel)
