import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134577_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134577_aux

theorem PEqualNP.Outside.L_meta_134577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17203999893694292865 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134577_aux.witness (by decide +kernel)
