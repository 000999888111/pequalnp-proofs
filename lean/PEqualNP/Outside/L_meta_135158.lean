import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135158_aux

theorem PEqualNP.Outside.L_meta_135158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (284386427648802546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135158_aux.witness (by decide +kernel)
