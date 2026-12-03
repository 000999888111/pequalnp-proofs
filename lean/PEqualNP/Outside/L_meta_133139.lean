import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133139_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [9, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133139_aux

theorem PEqualNP.Outside.L_meta_133139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299225719389532288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133139_aux.witness (by decide +kernel)
