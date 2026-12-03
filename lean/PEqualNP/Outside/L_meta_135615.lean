import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135615_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_135615_aux

theorem PEqualNP.Outside.L_meta_135615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17812848351638786047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135615_aux.witness (by decide +kernel)
