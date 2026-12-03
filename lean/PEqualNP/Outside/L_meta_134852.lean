import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134852_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [7, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134852_aux

theorem PEqualNP.Outside.L_meta_134852 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13853283970362018314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134852_aux.witness (by decide +kernel)
