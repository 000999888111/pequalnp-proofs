import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134839_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134839_aux

theorem PEqualNP.Outside.L_meta_134839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587190659392668983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134839_aux.witness (by decide +kernel)
