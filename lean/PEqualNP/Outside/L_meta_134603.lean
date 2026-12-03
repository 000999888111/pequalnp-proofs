import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134603_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [16, 0]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134603_aux

theorem PEqualNP.Outside.L_meta_134603 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445897517060631055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134603_aux.witness (by decide +kernel)
