import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134049_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134049_aux

theorem PEqualNP.Outside.L_meta_134049 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493489867418767104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134049_aux.witness (by decide +kernel)
