import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134651_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134651_aux

theorem PEqualNP.Outside.L_meta_134651 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (890600415796461048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134651_aux.witness (by decide +kernel)
