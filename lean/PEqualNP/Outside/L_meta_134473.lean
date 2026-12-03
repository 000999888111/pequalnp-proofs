import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134473_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [15, 12]⟩], 16⟩

end PEqualNP.Outside.L_meta_134473_aux

theorem PEqualNP.Outside.L_meta_134473 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14705040441679740510 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134473_aux.witness (by decide +kernel)
