import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131577_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131577_aux

theorem PEqualNP.Outside.L_meta_131577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12316926133643280384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131577_aux.witness (by decide +kernel)
