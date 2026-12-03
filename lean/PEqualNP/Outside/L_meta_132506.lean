import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132506_aux

theorem PEqualNP.Outside.L_meta_132506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617009525740600048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132506_aux.witness (by decide +kernel)
