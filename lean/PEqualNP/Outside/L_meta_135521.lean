import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_135521_aux

theorem PEqualNP.Outside.L_meta_135521 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363896274797474602 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135521_aux.witness (by decide +kernel)
