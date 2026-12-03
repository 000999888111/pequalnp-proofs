import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131487_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131487_aux

theorem PEqualNP.Outside.L_meta_131487 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17154192357211500367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131487_aux.witness (by decide +kernel)
