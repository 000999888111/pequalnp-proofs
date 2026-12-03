import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135629_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135629_aux

theorem PEqualNP.Outside.L_meta_135629 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420848030269017519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135629_aux.witness (by decide +kernel)
