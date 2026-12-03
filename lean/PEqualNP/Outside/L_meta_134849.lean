import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134849_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134849_aux

theorem PEqualNP.Outside.L_meta_134849 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223209310950812672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134849_aux.witness (by decide +kernel)
