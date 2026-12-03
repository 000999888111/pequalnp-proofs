import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135577_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135577_aux

theorem PEqualNP.Outside.L_meta_135577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361420244753974528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135577_aux.witness (by decide +kernel)
