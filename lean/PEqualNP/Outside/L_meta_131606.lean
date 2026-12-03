import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131606_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131606_aux

theorem PEqualNP.Outside.L_meta_131606 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221483869102541659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131606_aux.witness (by decide +kernel)
