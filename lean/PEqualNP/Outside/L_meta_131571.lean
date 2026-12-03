import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131571_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131571_aux

theorem PEqualNP.Outside.L_meta_131571 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9151949973406485002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131571_aux.witness (by decide +kernel)
