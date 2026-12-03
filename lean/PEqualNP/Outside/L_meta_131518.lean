import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131518_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131518_aux

theorem PEqualNP.Outside.L_meta_131518 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216203169984151423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131518_aux.witness (by decide +kernel)
