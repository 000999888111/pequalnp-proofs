import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134542_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134542_aux

theorem PEqualNP.Outside.L_meta_134542 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11065513128212074112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134542_aux.witness (by decide +kernel)
