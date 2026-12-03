import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134614_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134614_aux

theorem PEqualNP.Outside.L_meta_134614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13513256891807494339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134614_aux.witness (by decide +kernel)
