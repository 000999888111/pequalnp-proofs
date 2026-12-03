import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134077_aux

theorem PEqualNP.Outside.L_meta_134077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917510113963729096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134077_aux.witness (by decide +kernel)
