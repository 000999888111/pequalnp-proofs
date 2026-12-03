import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135574_aux

theorem PEqualNP.Outside.L_meta_135574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787372638003326464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135574_aux.witness (by decide +kernel)
