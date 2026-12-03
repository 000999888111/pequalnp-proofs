import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132281_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132281_aux

theorem PEqualNP.Outside.L_meta_132281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259495391869556160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132281_aux.witness (by decide +kernel)
