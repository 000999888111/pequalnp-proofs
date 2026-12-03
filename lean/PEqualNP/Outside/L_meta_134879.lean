import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134879_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.and, [3, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134879_aux

theorem PEqualNP.Outside.L_meta_134879 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13859247676978364484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134879_aux.witness (by decide +kernel)
