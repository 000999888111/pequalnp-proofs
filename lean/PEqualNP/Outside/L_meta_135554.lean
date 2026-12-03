import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135554_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135554_aux

theorem PEqualNP.Outside.L_meta_135554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379640875057746417 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135554_aux.witness (by decide +kernel)
