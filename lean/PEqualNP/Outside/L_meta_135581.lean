import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135581_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_135581_aux

theorem PEqualNP.Outside.L_meta_135581 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413106970174695464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135581_aux.witness (by decide +kernel)
