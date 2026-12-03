import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135230_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135230_aux

theorem PEqualNP.Outside.L_meta_135230 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014285336807403008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135230_aux.witness (by decide +kernel)
