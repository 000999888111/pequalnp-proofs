import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131653_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [7, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131653_aux

theorem PEqualNP.Outside.L_meta_131653 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437736325555921024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131653_aux.witness (by decide +kernel)
