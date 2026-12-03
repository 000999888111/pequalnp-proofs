import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132449_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132449_aux

theorem PEqualNP.Outside.L_meta_132449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (215890200511901936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132449_aux.witness (by decide +kernel)
