import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135343_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135343_aux

theorem PEqualNP.Outside.L_meta_135343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948935047974875360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135343_aux.witness (by decide +kernel)
