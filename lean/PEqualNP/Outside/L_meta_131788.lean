import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131788_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_131788_aux

theorem PEqualNP.Outside.L_meta_131788 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927580575588997341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131788_aux.witness (by decide +kernel)
