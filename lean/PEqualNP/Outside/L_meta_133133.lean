import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133133_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133133_aux

theorem PEqualNP.Outside.L_meta_133133 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899595774428147 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133133_aux.witness (by decide +kernel)
