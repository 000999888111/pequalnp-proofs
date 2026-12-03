import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134865_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_134865_aux

theorem PEqualNP.Outside.L_meta_134865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12379273636749298632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134865_aux.witness (by decide +kernel)
